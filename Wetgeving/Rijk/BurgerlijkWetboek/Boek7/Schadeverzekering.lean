import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevolgenOvereenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopAflevering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.VerzekeringUitkering

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 2: schadeverzekering, belang, overgang, uitsluitingen en omvang van de uitkering (art. 7:944–7:953 en 7:955–7:960)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De rechten van en tegen anderen staan in `SchadeverzekeringVerhaal.lean`: de benadeelde (7:954), andere verzekeraars (7:961), de aansprakelijke derde (7:962) en de tabel van dwingend recht (7:963).

**Lezingen.**
1. *De maand van 7:948 lid 2.* Zij begint na de dag van de overgang. Eindigt zij in een weekend of op een feestdag, dan loopt zij door tot en met de eerstvolgende werkdag (Algemene termijnenwet art. 1), en de verzekering dus ook, want het is één termijn. Andere lezing:
   alleen de tijd om te verklaren wordt langer. Gaat het risico over op de laatste dag van een korte maand, dan telt de hele volgende maand mee: na 28 februari tot en met 31 maart (`termijnEindeMaanden`). Andere lezing: tot en met 28 maart.
2. *"Binnen die termijn" (7:948 lid 2).* Een verklaring van vóór de overgang is niet binnen de termijn. Andere lezing: zij werkt vanaf de overgang.
3. *Overgang met het risico (7:948 lid 1).* De rechten gaan over op de dag waarop het risico overgaat, ook als de overdracht op een andere dag valt.
4. *Premie op de dag van de verklaring (7:948 lid 3).* "voordat": een premie die op die dag zelf verschijnt, is al voor de nieuwe verzekerde. De bepaling zegt alleen wie de eerdere premies niet verschuldigd is; de latere gaan volgens lid 1 mee over.
5. *Opzeggen met een maand (7:948 lid 2 en 7:950).* De maand wordt teruggerekend van de laatste dag van de verzekering en niet verschoven, zoals bij 7:940.
6. *Negen maanden (7:950).* Zij lopen voor ieder vanaf de eigen bekendheid met het overlijden. Een termijn van meer dan drie maanden verschuift niet (Algemene termijnenwet art. 4 onder a).
7. *Aanwijzing bij een verhandelbare polis (7:949).* Art. 6:253 lid 2 en 7:947 gelden beide niet, dus geen van beide geeft een bevoegdheid om te herroepen.
8. *Totaal verlies en onderverzekering (7:958 lid 5).* De waarde waarmee de som wordt vergeleken, is bij lid 2 de waarde van het verzekerde belang en bij lid 4 de waarde van de onbeschadigde zaak.
9. *Som als grens (7:955 met 7:958).* Ook na de vermindering van lid 5 is de som het hoogste bedrag. Dat telt alleen als de kosten van herstel hoger zijn dan de waarde van de zaak.
10. *Te veel (7:960).* Wat de verzekerde meer zou krijgen dan zonder "duidelijk voordeliger positie" kan, valt weg. Andere lezing: dan vervalt de hele vergoeding.
11. *Wetenschap van één (7:957 lid 1).* "Zodra de verzekeringnemer of de verzekerde … op de hoogte is, of behoort te zijn, is elk hunner … verplicht": weet een van beiden het, dan zijn beiden verplicht. Wie zelf niets weet, zal meestal niet "in de gelegenheid" zijn. Andere lezing: ieder is pas
   verplicht als hij het zelf weet of behoort te weten.
12. *Een nalatige en een andere verzekerde (7:957 lid 3).* De verzekeraar kan alleen de uitkering aan de nalatige verzekerde zelf verminderen, zoals 7:952 alleen treft wie de schade veroorzaakte. Andere lezing: "de uitkering" is die aan alle verzekerden.
13. *"Nimmer" (7:953).* Een verbod om feiten te erkennen heeft ook geen gevolg als de erkende feiten niet kloppen. De tweede zin geldt net als de eerste alleen bij een verzekering tegen aansprakelijkheid. Andere lezing: de tweede zin geldt bij elke verzekering.

**Invoer.** Open normen zoals "redelijke grenzen", "duidelijk voordeliger", "roekeloosheid" en of herkrijging "te verwachten" is. Bedragen in centen, naar beneden afgerond.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)
open AlgemeneTermijnenwet (verschuif art4_uitgesloten)

/-! ## Wat schadeverzekering is en wie verzekerde is (art. 7:944, 7:945 en 7:949) -/

/-- Waartoe een verzekering strekt (art. 7:944). -/
@[artikel "7:944"]
structure Verzekeringsstrekking where
  /-- Zij strekt tot vergoeding van schade, en niet tot een vast bedrag dat losstaat van de schade. -/
  totVergoeding : Bool := true
  /-- Het nadeel waar het om gaat. -/
  post : Schadepost := .geledenVerlies
  /-- De verzekerde "zou" deze schade "kunnen lijden". -/
  verzekerdeKanLijden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:944: een schadeverzekering strekt "tot vergoeding van vermogensschade die de verzekerde zou kunnen lijden". Wat vermogensschade is, zeggen 6:95 en 6:96. -/
@[artikel "7:944", artikel "6:95" 1, artikel "6:96" 1]
def Verzekeringsstrekking.isSchadeverzekering (s : Verzekeringsstrekking) : Bool := s.totVergoeding && s.post.vermogensschade && s.verzekerdeKanLijden

/-- Art. 7:944 met 7:925 lid 1: de soort verzekering. Wat geen schadeverzekering is, is een sommenverzekering. `tegenAansprakelijkheid`: zij dekt de aansprakelijkheid van de verzekerde, en of zij verplicht is. -/
@[artikel "7:944", artikel "7:925" 1]
def Verzekeringsstrekking.soort (s : Verzekeringsstrekking) (tegenAansprakelijkheid : Option Bool) : Verzekeringssoort := if s.isSchadeverzekering then tegenAansprakelijkheid.elim .schade .aansprakelijkheid else .sommen

/-- **Een verzekering die een vast bedrag geeft, of die geen vermogensschade vergoedt, is geen schadeverzekering.** Gederfde winst is wel vermogensschade, ergernis niet. Een verzekering tegen aansprakelijkheid is een schadeverzekering. -/
theorem art7_944_vermogensschade (s : Verzekeringsstrekking) (a : Option Bool) (v : Bool) : (s.soort a).isSchade = s.isSchadeverzekering ∧ ({} : Verzekeringsstrekking).soort none = .schade ∧ ({} : Verzekeringsstrekking).soort (some v) = .aansprakelijkheid v ∧
    ({ post := .gederfdeWinst } : Verzekeringsstrekking).isSchadeverzekering = true ∧ ({ post := .overigNadeel } : Verzekeringsstrekking).isSchadeverzekering = false ∧ ({ totVergoeding := false } : Verzekeringsstrekking).isSchadeverzekering = false ∧
    ({ verzekerdeKanLijden := false } : Verzekeringsstrekking).isSchadeverzekering = false := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases h : s.isSchadeverzekering <;> cases a <;> simp [Verzekeringsstrekking.soort, h, Verzekeringssoort.isSchade]

/-- Art. 7:945: de verzekerde: wie bij "door hem geleden schade" recht op vergoeding heeft of dat door aanvaarding kan krijgen. `eigenSchade`: de uitkering waar zijn positie over gaat, vergoedt schade die hijzelf lijdt. -/
@[artikel "7:945", artikel "7:926" 2]
def art7_945_verzekerde (p : Uitkeringspositie) (eigenSchade : Bool) : Bool := eigenSchade && p.gerechtigde

/-- **De bank die de uitkering voor het afgebrande huis ontvangt, is wel gerechtigde maar geen verzekerde**: de schade is van de eigenaar. Elke verzekerde is ook gerechtigde. -/
theorem art7_945_en_926 (p : Uitkeringspositie) (e : Bool) : art7_945_verzekerde .recht false = false ∧ Uitkeringspositie.recht.gerechtigde = true ∧ [Uitkeringspositie.recht, .kanAanvaarden, .geen].map (art7_945_verzekerde · true) = [true, true, false] ∧
    (art7_945_verzekerde p e = true → p.gerechtigde = true) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h; simp only [art7_945_verzekerde, Bool.and_eq_true] at h; exact h.2

/-- Het stuk dat iemand in handen heeft (art. 7:949). -/
@[artikel "7:949"]
inductive Verzekeringsstuk where
  | polis
  /-- "een ander door de verzekeraar afgegeven bewijsstuk" -/
  | anderBewijsstuk (doorVerzekeraarAfgegeven : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:949: geldt de houder van het stuk als verzekerde? Alleen bij een verzekering van art. 7:932 lid 3, tweede zin, en als het verzekerde belang bij hem berust. -/
@[artikel "7:949", artikel "7:932" 3]
def art7_949_houderIsVerzekerde (v : Verzekering) (zakenViaDocumenten : Bool) (stuk : Verzekeringsstuk) (belangBijHem : Bool) : Bool :=
  v.onderTitel && art7_932_lid3_verhandelbaar v zakenViaDocumenten && belangBijHem && match stuk with
    | .polis => true
    | .anderBewijsstuk a => a

/-- **Wie de toonderpolis én de lading heeft, is verzekerde; wie alleen het papier heeft, niet.** Bij een gewone polis op naam zegt het papier niets, en bij herverzekering geldt deze regel niet. -/
theorem art7_949_toonder : let t : Verzekering := { toonderOfOrder := true }
    art7_949_houderIsVerzekerde t false .polis true = true ∧ art7_949_houderIsVerzekerde t false .polis false = false ∧ art7_949_houderIsVerzekerde {} false .polis true = false ∧ art7_949_houderIsVerzekerde {} true .polis true = true ∧
    art7_949_houderIsVerzekerde t false (.anderBewijsstuk true) true = true ∧ art7_949_houderIsVerzekerde t false (.anderBewijsstuk false) true = false ∧ art7_949_houderIsVerzekerde { t with herverzekering := true } false .polis true = false := by decide

/-! ## Wiens belang is gedekt (art. 7:946) -/

/-- Een zaak van echtgenoten of geregistreerde partners (art. 7:946 lid 2). -/
@[artikel "7:946" 2, artikel "1:94" 2]
inductive Partnerzaak where
  /-- Zij hebben de gemeenschap van art. 1:94, zoals die geldt als zij sinds 1 januari 2018 is ontstaan. `voorwaardenOokErfenis`: huwelijkse voorwaarden brengen ook erfenissen en giften erin (lid 4). -/
  | wettelijk (goed : Huwelijksgoed) (voorwaardenOokErfenis : Bool := false)
  /-- Een andere gemeenschap: van voor die datum, of volgens huwelijkse voorwaarden. Of de zaak erin valt, is invoer: het overgangsrecht staat niet in Boek 1. -/
  | andereGemeenschap (valtErin : Bool)
  deriving DecidableEq, Repr

/-- Valt de zaak in een gemeenschap? -/
@[artikel "7:946" 2, artikel "1:94" 2]
def Partnerzaak.gemeenschappelijk : Partnerzaak → Bool
  | .wettelijk g v => g.inGemeenschap v
  | .andereGemeenschap e => e

/-- Een belang bij wat verzekerd is (art. 7:946). -/
@[artikel "7:946" 1, artikel "7:946" 2]
structure Verzekerdbelang where
  /-- Het is een belang van de verzekeringnemer. -/
  vanNemer : Bool := false
  /-- Lid 2: het is het belang van een van beide echtgenoten of geregistreerde partners bij deze verzekerde zaak. -/
  partnerzaak : Option Partnerzaak := none
  /-- Wat partijen over dit belang zijn overeengekomen; `none`: niets. -/
  afgesproken : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:946: is dit belang gedekt? Zonder afspraak alleen dat van de verzekeringnemer (lid 1), en bij een zaak die door huwelijk of geregistreerd partnerschap in een gemeenschap valt dat van beide deelgenoten (lid 2). -/
@[artikel "7:946" 1, artikel "7:946" 2]
def Verzekerdbelang.gedekt (b : Verzekerdbelang) : Bool := b.afgesproken.getD (b.vanNemer || b.partnerzaak.any (·.gemeenschappelijk))

/-- **Verzekert één echtgenoot de auto die van beiden is, dan is ook de ander verzekerd.** In de gemeenschap van art. 1:94 valt de auto die zij al voor het huwelijk had daar niet onder, en het geërfde schilderij alleen als de huwelijkse voorwaarden dat regelen. In een oudere of algehele gemeenschap kan
dat anders zijn. De spullen van een huisgenoot zijn alleen verzekerd als dat is afgesproken. -/
theorem art7_946_echtgenoot : let samen : Huwelijksgoed := { verkrijging := .tijdensTegenBetaling 0 20000 }; let erfenis : Huwelijksgoed := { verkrijging := .erfenisOfGift }; let g (b : Verzekerdbelang) := b.gedekt; let p (z : Partnerzaak) := ({ partnerzaak := some z } : Verzekerdbelang).gedekt
    g { vanNemer := true } = true ∧ g {} = false ∧ g { afgesproken := some true } = true ∧ g { vanNemer := true, afgesproken := some false } = false ∧ p (.wettelijk samen) = true ∧ p (.wettelijk { verkrijging := .voorafEigen }) = false ∧
    p (.wettelijk erfenis) = false ∧ p (.wettelijk erfenis true) = true ∧ p (.andereGemeenschap true) = true ∧ p (.andereGemeenschap false) = false := by decide

/-! ## Een derde aanwijzen en dat herroepen (art. 7:947) -/

/-- Art. 7:947 met 7:949: laat dit artikel toe dat de verzekeringnemer op dag `op` de aanwijzing herroept van een derde aan wie bij schade moet worden uitgekeerd? Alleen met medewerking van de verzekeraar of van de derde, en voor schade die dan al is gevallen (`schadeOp`) niet met
de verzekeraar alleen. `verhandelbaar`: art. 7:932 lid 3, tweede zin, geldt (lezing 7). -/
@[artikel "7:947", artikel "7:949"]
def art7_947_herroepbaar (verhandelbaar metVerzekeraar metDerde : Bool) (schadeOp : Option Dag) (op : Dag) : Bool := !verhandelbaar && (metDerde || (metVerzekeraar && !schadeOp.any (· ≤ op)))

/-- **Na de brand kunnen verzekeringnemer en verzekeraar de aangewezen bank niet meer samen passeren.** Daarvoor wel, en met de bank erbij altijd. In zijn eentje kan de verzekeringnemer het nooit. -/
theorem art7_947_naDeBrand (v : Bool) (s : Option Dag) (d : Dag) : art7_947_herroepbaar false false false s d = false ∧ art7_947_herroepbaar false v true s d = true ∧ art7_947_herroepbaar false true false none d = true ∧ art7_947_herroepbaar false true false (some d) d = false ∧
    art7_947_herroepbaar false true false (some (d + 1)) d = true ∧ art7_947_herroepbaar true v true s d = false := by
  simp [art7_947_herroepbaar]

/-- **Een gewoon derdenbeding kan de maker alleen herroepen zolang de derde niet heeft aanvaard (6:253 lid 2); bij een schadeverzekering kan dat niet.** Dezelfde herroeping op dag `h` haalt een gewoon beding weg, en is hier zonder medewerking niet toegestaan. -/
theorem art7_947_en_6_253 (d h : Dag) (hd : h < d) (s : Option Dag) : ({ aanvaardOp := some d, herroepenOp := some h } : Derdenbeding).vanaf = none ∧ art7_947_herroepbaar false false false s h = false := by
  simp [Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste, hd, art7_947_herroepbaar]

/-! ## De verzekering gaat mee met de zaak (art. 7:948) -/

/-- Wat wordt overgedragen (art. 7:948 lid 1). -/
@[artikel "7:948" 1]
inductive Verzekerdgoed where
  | zaak
  /-- "een beperkt recht waaraan een zaak is onderworpen" -/
  | beperktRechtOpZaak
  /-- Bijvoorbeeld een vordering. -/
  | ander
  deriving DecidableEq, Repr

/-- Wat de verzekering dekt (art. 7:948 lid 1). -/
@[artikel "7:948" 1]
inductive Polisdekking where
  /-- "het belang van de vervreemder bij het behoud van de zaak" -/
  | behoudVanZaak
  /-- Een bijkomstige verzekering. `zelfdeOvereenkomst`: bij dezelfde overeenkomst tot stand gekomen als die voor het behoud van de zaak. -/
  | bijkomstig (zelfdeOvereenkomst : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Een verzekerde zaak of een recht daarop wordt overgedragen (art. 7:948). -/
@[artikel "7:948" 1, artikel "7:948" 2, artikel "7:948" 4, artikel "7:948" 5, artikel "7:949"]
structure Polisovergang where
  goed : Verzekerdgoed := .zaak
  dekking : Polisdekking := .behoudVanZaak
  /-- Het gedekte belang bij de zaak is dat van de vervreemder. -/
  belangVanVervreemder : Bool := true
  /-- Uit de rechtshandeling waarbij het goed wordt overgedragen, volgt dat de verzekering niet overgaat. -/
  uitgeslotenBijOverdracht : Bool := false
  /-- De nieuwe belanghebbende verklaarde aan de verzekeraar dat hij de overgang niet wil. -/
  verkrijgerWilNiet : Bool := false
  /-- Lid 5: de verzekering wijst de verkrijger aan als derde van art. 7:947. -/
  wijstVerkrijgerAan : Bool := false
  /-- Art. 7:949: een verzekering van art. 7:932 lid 3, tweede zin. -/
  verhandelbaar : Bool := false
  /-- De dag waarop het risico op de verkrijger overgaat. -/
  risicoOp : Dag
  /-- Lid 2: zijn verklaring aan de verzekeraar dat hij de overeenkomst voortzet. -/
  voortzetting : Option Bezorging := none
  /-- Lid 2, tweede zin: de opzegging door de verzekeraar en de laatste dag waartegen hij opzegt. -/
  opzegging : Option (Verzekeraarsmededeling × Dag) := none
  /-- De laatste dag volgens de overeenkomst zelf; `none`: geen vaste einddag. -/
  contractseinde : Option Dag := none
  /-- Lid 4: opzeggingen "uit anderen hoofde". -/
  andereOpzeggingen : List Verzekeringsopzegging := []
  deriving DecidableEq, Repr

namespace Polisovergang

/-- Art. 7:948 lid 1 en 5 met 7:949: gaat de verzekering over op de verkrijger? -/
@[artikel "7:948" 1, artikel "7:948" 5, artikel "7:949"]
def gaatOver (p : Polisovergang) : Bool :=
  p.goed != .ander && p.belangVanVervreemder && (p.dekking == .behoudVanZaak || p.dekking == .bijkomstig true) && !p.uitgeslotenBijOverdracht && !p.verkrijgerWilNiet && !p.wijstVerkrijgerAan && !p.verhandelbaar

/-- Art. 7:948 lid 2, eerste zin: de laatste dag van de maand na de overgang (lezing 1 en 3). -/
@[artikel "7:948" 2]
def eindeMaand (p : Polisovergang) : Dag := verschuif (termijnEindeMaanden p.risicoOp 1)

/-- Art. 7:948 lid 2, eerste zin: de dag waarop de nieuwe verzekerde de overeenkomst voortzette; `none`: niet of niet binnen de maand. -/
@[artikel "7:948" 2, artikel "3:37" 3]
def voortgezetOp (p : Polisovergang) : Option Dag := (p.voortzetting.bind (·.werktOp)).filter fun d => decide (p.risicoOp ≤ d) && decide (d ≤ p.eindeMaand)

/-- Art. 7:948 lid 2, tweede zin: de laatste dag van de verzekering na een opzegging door de verzekeraar binnen twee maanden na de voortzetting, met een termijn van een maand (lezing 5). -/
@[artikel "7:948" 2, artikel "7:933" 1]
def opgezegdTegen (p : Polisovergang) : Option Dag :=
  p.voortgezetOp.bind fun v => p.opzegging.bind fun (m, tegen) => m.werktOp.bind fun o => if v ≤ o ∧ o ≤ verschuif (termijnEindeMaanden v 2) ∧ maandenLater o 1 ≤ tegen then some tegen else none

/-- Art. 7:948 lid 2 en 4: de laatste dag van de verzekering; `none`: er is nog geen einde. Lid 2 verlengt de overeenkomst niet en laat andere opzeggingen toe, dus het vroegste einde telt. -/
@[artikel "7:948" 2, artikel "7:948" 4, artikel "7:940" 1]
def laatsteDag (p : Polisovergang) : Option Dag :=
  let anders := (p.andereOpzeggingen.filter (·.geldig)).foldr (fun o r => eerste (some o.tegen) r) p.contractseinde
  if p.gaatOver then eerste anders (if p.voortgezetOp.isSome then p.opgezegdTegen else some p.eindeMaand) else anders

/-- Art. 7:948 lid 3: is de premie die op dag `verschenen` verschijnt voor de nieuwe verzekerde? Zo niet, en verschijnt zij voor zijn verklaring, dan is zij "uitsluitend" voor de verzekeringnemer (lezing 4). Na het einde van de verzekering is er geen premie voor hem. -/
@[artikel "7:948" 3]
def premieVoorNieuwe (p : Polisovergang) (verschenen : Dag) : Bool := p.gaatOver && p.voortgezetOp.any (· ≤ verschenen) && p.laatsteDag.all (verschenen ≤ ·)

end Polisovergang

/-- **Wie een huis koopt, krijgt de opstalverzekering erbij**, en de bijkomstige dekking van dezelfde polis ook. Niet als het koopcontract dat uitsluit, als de koper het de verzekeraar laat weten, als de polis hem al aanwijst of als het om een polis aan toonder gaat. -/
theorem art7_948_lid1_5_huis (d : Dag) : let p : Polisovergang := { risicoOp := d }
    (∀ q ∈ [p, { p with goed := .beperktRechtOpZaak }, { p with dekking := .bijkomstig true }], q.gaatOver = true) ∧
    (∀ q ∈ [{ p with goed := .ander }, { p with dekking := .bijkomstig false }, { p with dekking := .ander }, { p with belangVanVervreemder := false }, { p with uitgeslotenBijOverdracht := true }, { p with verkrijgerWilNiet := true }, { p with wijstVerkrijgerAan := true }, { p with verhandelbaar := true }], q.gaatOver = false) := by
  simp [Polisovergang.gaatOver]

/-- **De koper is een maand gedekt en moet dan iets van zich laten horen.** Ging het risico op 10 maart 2026 over, dan eindigt de verzekering op vrijdag 10 april, tenzij hij uiterlijk die dag verklaart haar voort te zetten. Een dag later is te laat, en van tevoren telt niet (lezing 2). Is de
laatste dag een zaterdag, dan loopt alles door tot en met maandag. -/
theorem art7_948_lid2_maand : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩; let zet (d : Dag) : Option Bezorging := some { bereikt := some d, zouBereikt := d }; let p : Polisovergang := { risicoOp := m 3 10 }
    p.laatsteDag = some (m 4 10) ∧ { p with voortzetting := zet (m 4 10) }.laatsteDag = none ∧ { p with voortzetting := zet (m 4 11) }.laatsteDag = some (m 4 10) ∧ { p with voortzetting := zet (m 3 10) }.laatsteDag = none ∧ { p with voortzetting := zet (m 3 9) }.laatsteDag = some (m 4 10) ∧
    { p with voortzetting := some { bereikt := none, zouBereikt := m 3 20 } }.laatsteDag = some (m 4 10) ∧ { p with risicoOp := m 3 11 }.laatsteDag = some (m 4 13) ∧ { p with verkrijgerWilNiet := true }.laatsteDag = none := by decide +kernel

/-- **Na een overgang op 28 februari loopt de maand tot en met 31 maart** (lezing 1), en na een overgang op 27 februari tot en met 27 maart. -/
theorem art7_948_lid2_maandeinde : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩; [m 2 28, m 2 27].map (fun d => ({ risicoOp := d } : Polisovergang).laatsteDag) = [some (m 3 31), some (m 3 27)] := by decide +kernel

/-- **Zet de koper voort, dan kan de verzekeraar nog twee maanden van hem af, met een maand opzegtermijn.** Na een verklaring op 20 maart 2026 kan dat tot en met 20 mei, tegen 20 juni of later. Opzeggen per telefoon werkt niet. -/
theorem art7_948_lid2_opzeggen : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩
    let p (m' : Verzekeraarsmededeling) (tegen : Dag) : Option Dag := ({ risicoOp := m 3 10, voortzetting := some { bereikt := some (m 3 20), zouBereikt := m 3 20 }, opzegging := some (m', tegen) } : Polisovergang).laatsteDag
    p (.brief (m 5 20)) (m 6 20) = some (m 6 20) ∧ p (.brief (m 5 21)) (m 7 20) = none ∧ p (.brief (m 5 20)) (m 6 19) = none ∧ p (.brief (m 3 20)) (m 4 20) = some (m 4 20) ∧ p (.brief (m 3 19)) (m 4 20) = none ∧ p { Verzekeraarsmededeling.brief (m 5 20) with vorm := .mondeling } (m 6 20) = none := by decide +kernel

/-- **Voortzetten maakt de polis niet langer.** Liep zij tot 1 april, dan eindigt zij ook na de overgang op 1 april, met of zonder verklaring. Ook een gewone opzegging tegen het einde van het verzekeringsjaar blijft mogelijk; een ongeldige opzegging verandert niets. -/
theorem art7_948_lid4_duur : let d (j a b : Nat) := Datum.nr ⟨j, a, b⟩; let e := d 2026 12 31; let p : Polisovergang := { risicoOp := d 2026 3 10 }; let voort : Option Bezorging := some { bereikt := some (d 2026 3 20), zouBereikt := d 2026 3 20 }
    let op (dag : Dag) : Verzekeringsopzegging := { door := voorbeeldopzegger true dag, tegen := e, weg := .eindePeriode e }
    { p with contractseinde := some (d 2026 4 1) }.laatsteDag = some (d 2026 4 1) ∧ { p with contractseinde := some (d 2026 4 1), voortzetting := voort }.laatsteDag = some (d 2026 4 1) ∧
    { p with voortzetting := voort, andereOpzeggingen := [op (d 2026 10 31)] }.laatsteDag = some e ∧ { p with voortzetting := voort, andereOpzeggingen := [op (d 2026 11 1)] }.laatsteDag = none ∧ { p with andereOpzeggingen := [op (d 2026 10 31)] }.laatsteDag = some (d 2026 4 10) := by decide +kernel

/-- **De premie van voor de verklaring blijft voor de verkoper, ook al was de koper toen al verzekerd.** Zet de koper niet voort, dan betaalt hij niets. Ook na het einde van de polis betaalt hij niets. -/
theorem art7_948_lid3_premie : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩; let p : Polisovergang := { risicoOp := m 3 10, voortzetting := some { bereikt := some (m 3 20), zouBereikt := m 3 20 } }
    p.premieVoorNieuwe (m 3 19) = false ∧ p.premieVoorNieuwe (m 3 20) = true ∧ { p with voortzetting := none }.premieVoorNieuwe (m 4 1) = false ∧ { p with verkrijgerWilNiet := true }.premieVoorNieuwe (m 4 1) = false ∧
    { p with contractseinde := some (m 4 1) }.premieVoorNieuwe (m 4 1) = true ∧ { p with contractseinde := some (m 4 1) }.premieVoorNieuwe (m 4 2) = false := by decide +kernel

/-- **Bij koop volgt de verzekering de aflevering (7:10).** Haalt de koper de kast op dag 10 op, dan begint zijn maand daar; komt hij niet opdagen, dan al op de dag van zijn verzuim. -/
theorem art7_948_en_7_10 (r : Dag) (k : Koopverloop) (h : k.gaatOver = some r) : ({ risicoOp := r } : Polisovergang).laatsteDag = k.gaatOver.map (fun d => verschuif (termijnEindeMaanden d 1)) ∧
    ({ afgeleverd := some 10 } : Koopverloop).gaatOver = some 10 ∧ ({ afgeleverd := some 10, koperInVerzuim := some 5 } : Koopverloop).gaatOver = some 5 := by
  refine ⟨?_, by decide, by decide⟩
  rw [h]; rfl

/-- **Verzekert een onderlinge het huis, dan neemt de koper met de polis ook het lidmaatschap over (2:62 onder b).** Gaat de verzekering niet over, dan blijft de verkoper lid. -/
theorem art7_948_en_2_62 (d : Dag) : let over (p : Polisovergang) := Verzekerde.draagtOver { lopend := 1 } { lopend := 0 } (if p.gaatOver then 1 else 0) 0 false false; let p : Polisovergang := { risicoOp := d }; let q := { p with uitgeslotenBijOverdracht := true }
    (over p).1.lid false = false ∧ (over p).2.lid false = true ∧ (over q).1.lid false = true ∧ (over q).2.lid false = false := by
  simp [Polisovergang.gaatOver, Verzekerde.draagtOver, Verzekerde.lid]

/-! ## De verzekeringnemer overlijdt (art. 7:950) -/

/-- Een opzegging na het overlijden van de verzekeringnemer (art. 7:950). -/
@[artikel "7:950", artikel "7:949", artikel "4:13" 1]
structure Overlijdensopzegging where
  /-- De verzekeraar, of iemand aan de kant van de verzekeringnemer. -/
  door : Verzekeringsopzegger
  /-- Aan de kant van de verzekeringnemer: de echtgenoot of geregistreerde partner zegt op; anders de erfgenamen. -/
  doorEchtgenoot : Bool := false
  /-- De dag waarop wie opzegt met het overlijden bekend werd. -/
  bekendOp : Dag
  /-- De laatste dag van de verzekering volgens de opzegging. -/
  tegen : Dag
  /-- Voor art. 4:13: erft de echtgenoot, hoe is de relatie, hoeveel kinderen erven er, en sloot de erflater de wettelijke verdeling uit? -/
  echtgenootErft : Bool := false
  relatie : Relatie := .gehuwd
  ervendeKinderen : Nat := 0
  verdelingUitgesloten : Bool := false
  /-- Art. 7:949: een verzekering van art. 7:932 lid 3, tweede zin. -/
  verhandelbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:950, tweede zin: wordt de nalatenschap volgens art. 4:13 verdeeld? -/
@[artikel "7:950", artikel "4:13" 1]
def Overlijdensopzegging.wettelijkVerdeeld (o : Overlijdensopzegging) : Bool := art4_13_vanToepassing o.echtgenootErft o.relatie o.ervendeKinderen o.verdelingUitgesloten

/-- Art. 7:950 met 7:949: eindigt de verzekering door deze opzegging op dag `tegen`? Binnen negen maanden na de bekendheid (lezing 6), met een termijn van een maand. Bij de wettelijke verdeling komt de bevoegdheid van de erfgenamen toe aan de echtgenoot. -/
@[artikel "7:950", artikel "7:949"]
def Overlijdensopzegging.geldig (o : Overlijdensopzegging) : Bool :=
  !o.verhandelbaar && (o.door.isVerzekeraar || o.doorEchtgenoot == o.wettelijkVerdeeld) && o.door.werktOp.any fun op => decide (o.bekendOp ≤ op) && decide (op ≤ termijnEindeMaanden o.bekendOp 9) && decide (maandenLater op 1 ≤ o.tegen)

/-- **Na het overlijden kunnen de erfgenamen en de verzekeraar negen maanden lang met een maand termijn opzeggen.** Hoorden zij het op 15 januari 2026, dan kan het tot en met 15 oktober. Negen maanden verschuiven niet naar een werkdag: 17 januari geeft zaterdag 17 oktober. Een brief die niet aankomt, telt niet. -/
theorem art7_950_negenMaanden : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩; let o (v : Bool) (op tegen : Dag) : Overlijdensopzegging := { door := voorbeeldopzegger v op, bekendOp := m 1 15, tegen := tegen }
    [true, false].all (fun v => (o v (m 10 15) (m 11 15)).geldig && !(o v (m 10 16) (m 11 30)).geldig && !(o v (m 10 15) (m 11 14)).geldig && !{ o v (m 10 15) (m 11 15) with verhandelbaar := true }.geldig && !{ o v (m 10 18) (m 11 30) with bekendOp := m 1 17 }.geldig &&
      { o v (m 10 17) (m 11 30) with bekendOp := m 1 17 }.geldig) = true ∧ art4_uitgesloten (.maanden 9) .overig = true ∧ art4_uitgesloten (.maanden 1) .overig = false ∧
    ({ door := .nemer { bezorging := { bereikt := none, zouBereikt := m 3 1 } }, bekendOp := m 1 15, tegen := m 11 30 } : Overlijdensopzegging).geldig = false := by decide +kernel

/-- **Wie nog niet van het overlijden weet, kan niet op deze grond opzeggen.** Op de dag waarop hij het hoort wel. -/
theorem art7_950_nietVoorBekendheid : let o (v : Bool) (op : Dag) : Overlijdensopzegging := { door := voorbeeldopzegger v op, bekendOp := 800000, tegen := 800100 }
    [true, false].all (fun v => (o v 800000).geldig && !(o v 799999).geldig) = true := by decide +kernel

/-- **Laat iemand een vrouw en kinderen achter, dan zegt zij op en niet de kinderen.** Is er geen kind dat erft, is de verdeling uitgesloten of erft zij niet, dan zijn het de erfgenamen. De verzekeraar kan het in beide gevallen. -/
theorem art7_950_wettelijkeVerdeling : let d := Datum.nr ⟨2026, 3, 2⟩; let o (v e : Bool) : Overlijdensopzegging := { door := voorbeeldopzegger v d, doorEchtgenoot := e, bekendOp := d, tegen := d + 40, echtgenootErft := true, ervendeKinderen := 2 }
    (o false true).geldig = true ∧ (o false false).geldig = false ∧ (o true false).geldig = true ∧
    (∀ q ∈ [fun e => { o false e with ervendeKinderen := 0 }, fun e => { o false e with verdelingUitgesloten := true }, fun e => { o false e with echtgenootErft := false }, fun e => { o false e with relatie := .tafelEnBedGescheiden }], (q true).geldig = false ∧ (q false).geldig = true) := by decide +kernel

/-! ## Welke oorzaak niet is gedekt (art. 7:951 en 7:952) -/

/-- Waardoor schade aan een zaak ontstond. Zaken hebben een nummer. -/
@[artikel "7:951"]
inductive Schadeoorzaak where
  | aardVan (zaak : Nat)
  | gebrekVan (zaak : Nat)
  | vanBuiten
  deriving DecidableEq, Repr

/-- Art. 7:951: vergoedt de verzekeraar de schade aan verzekerde zaak `beschadigd` niet? Dat is zo bij schade door "de aard of een gebrek van die zaak" zelf. -/
@[artikel "7:951"]
def Schadeoorzaak.uitgesloten (beschadigd : Nat) : Schadeoorzaak → Bool
  | .aardVan z | .gebrekVan z => z == beschadigd
  | .vanBuiten => false

/-- **De doorgebrande wasmachine zelf is niet gedekt, de keuken die daardoor afbrandt wel.** Fruit dat uit zichzelf rot, is ook niet gedekt. -/
theorem art7_951_wasmachine (machine keuken : Nat) (h : machine ≠ keuken) : (Schadeoorzaak.gebrekVan machine).uitgesloten machine = true ∧ (Schadeoorzaak.gebrekVan machine).uitgesloten keuken = false ∧ (Schadeoorzaak.aardVan machine).uitgesloten machine = true ∧
    (Schadeoorzaak.aardVan machine).uitgesloten keuken = false ∧ Schadeoorzaak.vanBuiten.uitgesloten machine = false := by
  simp [Schadeoorzaak.uitgesloten, h]

/-- Hoe iemand aan het ontstaan van de schade bijdroeg (art. 7:952). -/
@[artikel "7:952"]
inductive Schadeschuld where
  | opzet
  | roekeloosheid
  /-- Gewone onvoorzichtigheid. -/
  | onvoorzichtigheid
  deriving DecidableEq, Repr

/-- Art. 7:952: "met opzet of door roekeloosheid". -/
@[artikel "7:952"]
def Schadeschuld.opzetOfRoekeloos : Schadeschuld → Bool
  | .opzet | .roekeloosheid => true
  | .onvoorzichtigheid => false

/-- Art. 7:952: krijgt deze verzekerde zijn schade niet vergoed? Alleen wie haar zelf zo veroorzaakte. `veroorzaakt`: wie bijdroeg en hoe. `tochGedekt`: de polis dekt deze schuld wel; dat mag, want 7:963 noemt dit artikel niet. -/
@[artikel "7:952"]
def art7_952_uitgesloten (verzekerde : Nat) (veroorzaakt : List (Nat × Schadeschuld)) (tochGedekt : Schadeschuld → Bool := fun _ => false) : Bool := veroorzaakt.any fun (p, s) => p == verzekerde && s.opzetOfRoekeloos && !tochGedekt s

vereist Zorgverzekeringswet art "15" lid 2 voor art7_952_uitgesloten omdat "een zorgverzekeraar mag een prestatie niet weigeren omdat het risico aan de verzekerde is te wijten"

/-- **Steekt de ene eigenaar het huis in brand, dan krijgt de andere verzekerde zijn schade nog vergoed.** Een polis kan roekeloosheid wel dekken. -/
theorem art7_952_brandstichter (a b : Nat) (h : a ≠ b) : art7_952_uitgesloten a [(a, .opzet)] = true ∧ art7_952_uitgesloten b [(a, .opzet)] = false ∧ art7_952_uitgesloten a [(b, .opzet), (a, .roekeloosheid)] = true ∧ art7_952_uitgesloten a [(a, .onvoorzichtigheid)] = false ∧
    art7_952_uitgesloten a [(a, .roekeloosheid)] (· == .roekeloosheid) = false ∧ art7_952_uitgesloten a [(a, .opzet)] (· == .roekeloosheid) = true := by
  simp [art7_952_uitgesloten, Schadeschuld.opzetOfRoekeloos, h]

/-- **Gewone onvoorzichtigheid kost de verzekerde bij zijn verzekeraar niets, en bij de aansprakelijke wel (6:101).** Droegen beiden evenveel bij, dan vergoedt de ander de helft en de verzekeraar alles. -/
theorem art7_952_en_6_101 (s : Nat) : ({ benadeelde := 1, plichtige := 1 } : EigenSchuld).vergoeding s = s / 2 ∧ (if art7_952_uitgesloten 1 [(1, .onvoorzichtigheid)] then 0 else s) = s := by
  simp [EigenSchuld.vergoeding, EigenSchuld.kantBenadeelde, art7_952_uitgesloten, Schadeschuld.opzetOfRoekeloos]

/-! ## Schuld erkennen (art. 7:953) -/

/-- Wat de verzekerde tegenover de benadeelde erkende (art. 7:953). -/
@[artikel "7:953"]
inductive Schulderkenning where
  /-- Feiten, zoals dat hij door rood reed. -/
  | vanFeiten
  /-- Dat hij voor dit bedrag aansprakelijk is. `werkelijk`: waarvoor hij dat is. -/
  | vanAansprakelijkheid (erkend werkelijk : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:953: voor welk bedrag een erkenning niet juist is. Bij feiten gaat het niet om een bedrag. -/
@[artikel "7:953"]
def Schulderkenning.teVeel : Schulderkenning → Nat
  | .vanFeiten => 0
  | .vanAansprakelijkheid erkend werkelijk => erkend - werkelijk

/-- Art. 7:953: kan overtreding van een verbod in de polis om dit te erkennen gevolg hebben? Bij een verzekering tegen aansprakelijkheid alleen voor wat te veel is erkend (`teVeel`), en bij feiten "nimmer" (lezing 13). Voor een andere verzekering en voor herverzekering geldt dit artikel niet. -/
@[artikel "7:953"]
def Schulderkenning.kanGevolgHebben (e : Schulderkenning) (v : Verzekering) : Bool := !v.onderTitel || !v.soort.isAansprakelijkheid || decide (0 < e.teVeel)

/-- **Wie eerlijk zegt dat hij door rood reed, kan dat niet worden tegengeworpen, en wie een juiste schuld erkent ook niet.** Erkent hij 500 te veel, dan telt alleen die 500. -/
theorem art7_953_eerlijk (n : Nat) (b : Bool) : let v : Verzekering := { soort := .aansprakelijkheid b }; let meer := Schulderkenning.vanAansprakelijkheid (n + 500) n
    Schulderkenning.vanFeiten.kanGevolgHebben v = false ∧ (Schulderkenning.vanAansprakelijkheid n n).kanGevolgHebben v = false ∧ meer.kanGevolgHebben v = true ∧ meer.teVeel = 500 ∧ (Schulderkenning.vanAansprakelijkheid 3 5).kanGevolgHebben v = false ∧
    (Schulderkenning.vanAansprakelijkheid (n + 1) n).kanGevolgHebben v = true ∧ (Schulderkenning.vanAansprakelijkheid n n).kanGevolgHebben {} = true ∧ Schulderkenning.vanFeiten.kanGevolgHebben { v with herverzekering := true } = true := by
  simp [Schulderkenning.kanGevolgHebben, Schulderkenning.teVeel, Verzekeringssoort.isAansprakelijkheid, Verzekering.onderTitel]

/-! ## De verzekerde som en de waarde (art. 7:955 en 7:956) -/

/-- Art. 7:955: wat de verzekeraar per voorval aan schadevergoeding betaalt. `voorvallen`: per voorval de schadeposten. De som is het hoogste bedrag voor "eenzelfde voorval" (lid 1) en wordt door een uitkering niet lager (lid 2). Kosten van art. 7:959 komen er apart bij. -/
@[artikel "7:955" 1, artikel "7:955" 2]
def art7_955_uitkeringen (som : Nat) (voorvallen : List (List Nat)) : List Nat := voorvallen.map fun posten => min som posten.sum

/-- **Na de eerste brand is de polis niet op: voor de tweede geldt weer de volle som.** Binnen één voorval tellen alle posten samen. -/
theorem art7_955_tweeBranden (som : Nat) (eerder : List (List Nat)) (nu : List Nat) : art7_955_uitkeringen 100 [[80, 70], [60], [100, 1]] = [100, 60, 100] ∧ art7_955_uitkeringen som (eerder ++ [nu]) = art7_955_uitkeringen som eerder ++ [min som nu.sum] := by
  refine ⟨by decide, by simp [art7_955_uitkeringen]⟩

/-- Een zaak die in de plaats van de verzekerde kan komen (art. 7:956). De velden zeggen of zij in dat opzicht gelijkwaardig is. -/
@[artikel "7:956"]
structure Vervangendezaak where
  prijs : Nat
  soort : Bool := true
  kwaliteit : Bool := true
  hoeveelheid : Bool := true
  staat : Bool := true
  ouderdom : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:956: "naar soort, kwaliteit, hoeveelheid, staat en ouderdom gelijkwaardig". -/
@[artikel "7:956"]
def Vervangendezaak.gelijkwaardig (z : Vervangendezaak) : Bool := z.soort && z.kwaliteit && z.hoeveelheid && z.staat && z.ouderdom

/-- Art. 7:956, tweede zin: de vervangingswaarde: wat nodig is om een gelijkwaardige zaak te krijgen, dus de laagste prijs daarvoor; `none`: er is er geen te koop. -/
@[artikel "7:956"]
def art7_956_vervangingswaarde (aanbod : List Vervangendezaak) : Option Nat := ((aanbod.filter (·.gelijkwaardig)).map (·.prijs)).min?

/-- **De vervangingswaarde van een vijf jaar oude fiets is de prijs van een vijf jaar oude fiets.** De nieuwe is niet gelijkwaardig, en de goedkopere in slechtere staat ook niet. -/
theorem art7_956_fiets : art7_956_vervangingswaarde [{ prijs := 90000, ouderdom := false }, { prijs := 30000 }, { prijs := 35000 }, { prijs := 10000, staat := false }] = some 30000 ∧
    (∀ z ∈ [({ prijs := 1, soort := false } : Vervangendezaak), { prijs := 1, kwaliteit := false }, { prijs := 1, hoeveelheid := false }, { prijs := 1, staat := false }, { prijs := 1, ouderdom := false }], art7_956_vervangingswaarde [z] = none) := by decide

/-- Naar welke waarde een zaak is verzekerd (art. 7:956 en 7:958 lid 4). -/
@[artikel "7:956", artikel "7:958" 4]
inductive Waardegrondslag where
  | herbouwwaarde
  | vervangingswaarde
  | nieuwwaarde
  /-- Een andere afgesproken grondslag. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:956, eerste zin: de grondslag voor deze zaak. Partijen kunnen een andere afspreken; 7:963 noemt dit artikel niet. -/
@[artikel "7:956"]
def art7_956_grondslag (gebouw : Bool) (afgesproken : Option Waardegrondslag) : Waardegrondslag := afgesproken.getD (if gebouw then .herbouwwaarde else .vervangingswaarde)

/-- **Een huis is verzekerd voor wat herbouwen kost, een fiets voor wat een even oude fiets kost**, tenzij bijvoorbeeld de nieuwwaarde is afgesproken. -/
theorem art7_956_huisEnFiets (g : Bool) (w : Waardegrondslag) : art7_956_grondslag true none = .herbouwwaarde ∧ art7_956_grondslag false none = .vervangingswaarde ∧ art7_956_grondslag g (some w) = w := ⟨rfl, rfl, rfl⟩

/-! ## Schade beperken (art. 7:957) -/

/-- Een maatregel die schade kan voorkomen of verminderen, gezien vanuit iemand die haar kan nemen (art. 7:957). -/
@[artikel "7:957" 1, artikel "7:957" 2]
structure Beredding where
  /-- Wie het is. -/
  persoon : Nat := 0
  /-- Hij is de verzekeringnemer. -/
  nemer : Bool := true
  /-- Hij is verzekerde; vaak is hij beide. -/
  verzekerde : Bool := true
  /-- De dag waarop hij wist dat het risico zich verwezenlijkte of dat dit ophanden was. -/
  opDeHoogte : Option Dag := none
  /-- De dag waarop hij dat behoorde te weten. -/
  behoordeTeWeten : Option Dag := none
  /-- De dag waarop de ander, dus de verzekerde of de verzekeringnemer, het wist of behoorde te weten (lezing 11). -/
  anderWist : Option Dag := none
  /-- "naar mate hij daartoe in de gelegenheid is" -/
  gelegenheid : Bool := true
  /-- "binnen redelijke grenzen" -/
  redelijk : Bool := true
  /-- Zij kan "tot voorkoming of vermindering van de schade … leiden". -/
  kanHelpen : Bool := true
  genomen : Bool := true
  /-- Wat het nemen van de maatregel kostte. -/
  kosten : Nat := 0
  /-- Schade aan zaken die daarbij zijn ingezet. -/
  schadeIngezet : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:957 lid 1: moet hij deze maatregel op dag `d` nemen? Genoeg is dat een van beiden, de verzekeringnemer of de verzekerde, het gevaar kent of behoort te kennen (lezing 11). -/
@[artikel "7:957" 1]
def Beredding.verplicht (b : Beredding) (d : Dag) : Bool := (b.nemer || b.verzekerde) && (eerste (eerste b.opDeHoogte b.behoordeTeWeten) b.anderWist).any (· ≤ d) && b.gelegenheid && b.redelijk && b.kanHelpen

vereist Zorgverzekeringswet art "15" lid 1 voor Beredding.verplicht omdat "bij een zorgverzekering geldt 7:957 niet"

/-- De dag waarop deze verzekeringnemer of verzekerde zelf het gevaar kende of behoorde te kennen. Wat een ander weet, telt niet. -/
@[artikel "7:957" 1]
def Beredding.wetenschap (b : Beredding) : Option Dag := if b.nemer || b.verzekerde then eerste b.opDeHoogte b.behoordeTeWeten else none

/-- Art. 7:957 lid 1: dezelfde maatregelen, waarbij voor ieder ook telt wat de anderen in de lijst weten (lezing 11). -/
@[artikel "7:957" 1]
def metElkaarsWetenschap (l : List Beredding) : List Beredding := l.map fun b => { b with anderWist := l.foldr (fun c r => eerste c.wetenschap r) b.anderWist }

/-- Art. 7:957 lid 2: wat de verzekeraar voor de op dag `d` genomen maatregelen vergoedt: de kosten en de schade aan ingezette zaken. Dat de maatregel hielp, is niet nodig. -/
@[artikel "7:957" 2]
def art7_957_lid2_vergoeding (maatregelen : List Beredding) (d : Dag) : Nat := (((metElkaarsWetenschap maatregelen).filter fun b => b.verplicht d && b.genomen).map fun b => b.kosten + b.schadeIngezet).sum

/-- Art. 7:957 lid 3: waartoe de verzekeraar de uitkering aan `ontvanger` kan verminderen als "de verzekerde" een plicht van lid 1 niet nakwam. `schade`: wat de verzekeraar daardoor lijdt. Verzuim van alleen de verzekeringnemer of van een andere verzekerde telt niet (lezing 12). -/
@[artikel "7:957" 3]
def art7_957_lid3_uitkering (maatregelen : List Beredding) (d : Dag) (uitkering schade : Nat) (ontvanger : Nat := 0) : Nat := if (metElkaarsWetenschap maatregelen).any fun b => b.persoon == ontvanger && b.verzekerde && b.verplicht d && !b.genomen then uitkering - schade else uitkering

/-- **Wie weet of hoort te weten dat het dak lekt, moet er iets aan doen, als hij dat kan en het redelijk is.** Een buurman hoeft volgens dit artikel niets. -/
theorem art7_957_lid1_wie : let b : Beredding := { opDeHoogte := some 10 }
    b.verplicht 10 = true ∧ b.verplicht 9 = false ∧ ({ behoordeTeWeten := some 10 } : Beredding).verplicht 10 = true ∧ ({} : Beredding).verplicht 10 = false ∧ { b with nemer := false }.verplicht 10 = true ∧ { b with verzekerde := false }.verplicht 10 = true ∧
    (∀ c ∈ [{ b with nemer := false, verzekerde := false }, { b with gelegenheid := false }, { b with redelijk := false }, { b with kanHelpen := false }], c.verplicht 10 = false) := by decide

/-- **Weet de huurder van de lekkage, dan is ook de eigenaar verplicht iets te doen**, als hij daartoe de gelegenheid heeft (lezing 11). -/
theorem art7_957_lid1_wetenschapVanEen : let eigenaar : Beredding := { anderWist := some 10 }
    eigenaar.verplicht 10 = true ∧ eigenaar.verplicht 9 = false ∧ { eigenaar with gelegenheid := false }.verplicht 10 = false ∧ { eigenaar with opDeHoogte := some 12 }.verplicht 10 = true := by decide

/-- **De nalatigheid van de ene verzekerde kost de andere niets, als die zelf geen plicht verzuimde** (lezing 12). Wist alleen de eerste van het gevaar maar kon ook de tweede iets doen, dan was ook hij verplicht en gaat er ook bij hem iets af. Wat een buitenstaander weet, verplicht hem niet, en een
maatregel die hij door de wetenschap van de eerste moest nemen, wordt hem vergoed. -/
theorem art7_957_lid3_andereVerzekerde : let b : Beredding := { persoon := 1, opDeHoogte := some 10, genomen := false }
    let ander : Beredding := { persoon := 2, genomen := false, kosten := 50 }; let u (l : List Beredding) := [1, 2].map (art7_957_lid3_uitkering l 10 1000 300 ·)
    u [b] = [700, 1000] ∧ u [b, ander] = [700, 700] ∧ u [b, { ander with gelegenheid := false }] = [700, 1000] ∧ u [b, { ander with genomen := true }] = [700, 1000] ∧ u [{ b with nemer := false, verzekerde := false }, ander] = [1000, 1000] ∧ u [{ b with nemer := false }, ander] = [700, 700] ∧
    u [{ b with verzekerde := false }, ander] = [1000, 700] ∧ u [{ b with opDeHoogte := none, behoordeTeWeten := some 10 }, ander] = [700, 700] ∧ art7_957_lid2_vergoeding [b, { ander with genomen := true }] 10 = 50 ∧ art7_957_lid2_vergoeding [{ ander with genomen := true }] 10 = 0 := by decide

/-- **De verzekeraar betaalt het zeil en de bedorven tapijten waarmee het water is tegengehouden.** Kosten van voor het gevaar, zoals gewoon onderhoud, vergoedt hij niet. -/
theorem art7_957_lid2_zeil : let b : Beredding := { opDeHoogte := some 10, kosten := 300, schadeIngezet := 200 }
    art7_957_lid2_vergoeding [b, { b with kosten := 50, schadeIngezet := 0 }] 10 = 550 ∧ art7_957_lid2_vergoeding [b] 9 = 0 ∧ art7_957_lid2_vergoeding [{ b with redelijk := false }] 10 = 0 ∧ art7_957_lid2_vergoeding [{ b with genomen := false }] 10 = 0 := by decide

/-- **Laat de verzekerde het water lopen, dan gaat af wat dat de verzekeraar kostte, en niet meer.** Was alleen de verzekeringnemer nalatig en is een ander verzekerd, dan krijgt die alles. -/
theorem art7_957_lid3_nalaten : let b : Beredding := { opDeHoogte := some 10, genomen := false }
    art7_957_lid3_uitkering [b] 10 1000 300 = 700 ∧ art7_957_lid3_uitkering [{ b with genomen := true }] 10 1000 300 = 1000 ∧ art7_957_lid3_uitkering [{ b with verzekerde := false }] 10 1000 300 = 1000 ∧ art7_957_lid3_uitkering [{ b with gelegenheid := false }] 10 1000 300 = 1000 ∧
    art7_957_lid3_uitkering [{ b with nemer := false }, { b with genomen := true }] 10 1000 300 = 700 := by decide

/-- **Redelijke kosten om schade te beperken vergoedt ook de aansprakelijke (6:96 lid 2 onder a).** De verzekeraar betaalt zoals hij alleen wat binnen redelijke grenzen blijft. -/
theorem art7_957_en_6_96 (r p : Bool) (k : Nat) : art7_957_lid2_vergoeding [{ opDeHoogte := some 1, redelijk := r, kosten := k }] 1 = if (Schadepost.voorkoming r).komtInAanmerking p then k else 0 := by
  cases r <;> simp [art7_957_lid2_vergoeding, metElkaarsWetenschap, Beredding.wetenschap, Beredding.verplicht, eerste, Schadepost.komtInAanmerking]

/-! ## Hoeveel de verzekeraar vergoedt (art. 7:958) -/

/-- Wat er met de verzekerde zaak is gebeurd (art. 7:958 lid 1). -/
@[artikel "7:958" 1]
inductive Zaaklot where
  /-- a: tenietgegaan. -/
  | tenietgegaan
  /-- b: zo beschadigd dat zij geen zaak van de verzekerde soort meer is. -/
  | soortVerloren
  /-- c: buiten de macht van de verzekerde geraakt. -/
  | kwijt (herkrijgingTeVerwachten : Bool)
  /-- Beschadigd, maar nog een zaak van de verzekerde soort. -/
  | beschadigd
  deriving DecidableEq, Repr

/-- Art. 7:958 lid 1: is er totaal verlies? -/
@[artikel "7:958" 1]
def Zaaklot.totaalVerlies : Zaaklot → Bool
  | .tenietgegaan | .soortVerloren => true
  | .kwijt h => !h
  | .beschadigd => false

/-- Art. 7:958 lid 5: bij onderverzekering wordt het bedrag verminderd in de verhouding van de som tot de waarde. -/
@[artikel "7:958" 5]
def naarSom (som waarde bedrag : Nat) : Nat := if som < waarde then bedrag * som / waarde else bedrag

/-- Schade aan een verzekerde zaak (art. 7:958). -/
@[artikel "7:958" 1, artikel "7:958" 2, artikel "7:958" 4, artikel "7:958" 5]
structure Zaakschade where
  lot : Zaaklot := .beschadigd
  grondslag : Waardegrondslag := .vervangingswaarde
  /-- De verzekerde waarde van de onbeschadigde zaak. -/
  waarde : Nat
  /-- Lid 2: de waarde van het verzekerde belang bij de zaak; voor een volle eigenaar meestal gelijk aan `waarde`. -/
  belang : Nat
  herstelkosten : Nat := 0
  /-- De "waardevermindering naar verkoopwaarde ondanks herstel". -/
  waardevermindering : Nat := 0
  /-- De verkoopwaarde van de restanten. -/
  restanten : Nat := 0
  /-- Lid 4: de verzekeraar kiest voor herstel. -/
  kiestHerstel : Bool := true
  som : Nat
  deriving DecidableEq, Repr

/-- Art. 7:958 lid 2 en 4: de schade voor de vermindering van lid 5. `none`: gedeeltelijke schade bij een andere grondslag dan vervangings-, herbouw- of nieuwwaarde; daarover zegt lid 4 niets. -/
@[artikel "7:958" 2, artikel "7:958" 4]
def Zaakschade.schade (z : Zaakschade) : Option Nat :=
  if z.lot.totaalVerlies then some z.belang
  else if z.lot != .beschadigd || z.grondslag == .anders then none
  else some (if z.kiestHerstel then z.herstelkosten + z.waardevermindering else z.waarde - z.restanten)

/-- Art. 7:958 lid 5 met 7:955 lid 1: wat de verzekeraar uitkeert, naar verhouding bij onderverzekering en nooit meer dan de som (lezing 8 en 9). -/
@[artikel "7:958" 2, artikel "7:958" 4, artikel "7:958" 5, artikel "7:955" 1]
def Zaakschade.uitkering (z : Zaakschade) : Option Nat := z.schade.map fun s => min z.som (naarSom z.som (if z.lot.totaalVerlies then z.belang else z.waarde) s)

/-- **Een gestolen auto is pas totaal verlies als hij vermoedelijk niet terugkomt.** -/
theorem art7_958_lid1_totaal : [Zaaklot.tenietgegaan, .soortVerloren, .kwijt false, .kwijt true, .beschadigd].map (·.totaalVerlies) = [true, true, true, false, false] := rfl

/-- **Wie een huis van vier ton voor twee ton verzekert, krijgt ook van een kleine brand maar de helft vergoed.** Bij een volle som krijgt hij alles. Bij totaal verlies telt zijn eigen belang: een mede-eigenaar voor de helft krijgt de helft van de waarde, en is met een som daarvoor niet onderverzekerd. -/
theorem art7_958_lid2_5_onderverzekerd : let z : Zaakschade := { grondslag := .herbouwwaarde, waarde := 400000, belang := 400000, herstelkosten := 50000, waardevermindering := 10000, som := 200000 }
    z.uitkering = some 30000 ∧ { z with som := 400000 }.uitkering = some 60000 ∧ { z with som := 399999 }.uitkering = some 59999 ∧ { z with lot := .tenietgegaan }.uitkering = some 200000 ∧ { z with lot := .tenietgegaan, som := 500000 }.uitkering = some 400000 ∧
    { z with lot := .tenietgegaan, belang := 200000 }.uitkering = some 200000 ∧ { z with lot := .tenietgegaan, belang := 300000, som := 150000 }.uitkering = some 150000 ∧ { z with som := 400000, herstelkosten := 450000 }.uitkering = some 400000 := by decide

/-- **De verzekeraar kiest: herstel met de waardevermindering erbij, of de waarde min wat de restanten opbrengen.** Dat geldt bij de drie genoemde grondslagen; voor een andere afgesproken waarde geeft lid 4 geen regel, en voor een gestolen zaak die terugkomt ook niet. -/
theorem art7_958_lid4_keuze : let z : Zaakschade := { waarde := 1000, belang := 1000, herstelkosten := 600, waardevermindering := 100, restanten := 250, som := 1000 }
    (∀ g ∈ [Waardegrondslag.herbouwwaarde, .vervangingswaarde, .nieuwwaarde], { z with grondslag := g }.uitkering = some 700 ∧ { z with grondslag := g, kiestHerstel := false }.uitkering = some 750) ∧
    { z with grondslag := .anders }.uitkering = none ∧ { z with grondslag := .anders, lot := .tenietgegaan }.uitkering = some 1000 ∧ { z with lot := .kwijt true }.uitkering = none := by decide

/-- **De som is nooit te overschrijden met schade aan de zaak**, ook niet door dure reparaties. -/
theorem art7_958_nooitBovenSom (z : Zaakschade) (u : Nat) (h : z.uitkering = some u) : u ≤ z.som := by
  simp only [Zaakschade.uitkering, Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  exact Nat.min_le_left _ _

/-- Wat er na het terugvinden moet gebeuren (art. 7:958 lid 3). -/
@[artikel "7:958" 3]
inductive Terugvindplicht where
  | terugbetaling (bedrag : Nat)
  | overdrachtVanZaak
  deriving DecidableEq, Repr

/-- Art. 7:958 lid 3: waarop de verzekeraar recht heeft als een zaak die buiten de macht van de verzekerde was geraakt, na de vergoeding weer te herkrijgen is. De verzekerde kiest; `houdtZaak`: hij betaalt terug. -/
@[artikel "7:958" 3]
def Zaakschade.naTerugvinden (z : Zaakschade) (vergoed : Nat) (voldaan herkrijgbaar houdtZaak : Bool) : Option Terugvindplicht :=
  if z.lot == .kwijt false && voldaan && herkrijgbaar then some (if houdtZaak then .terugbetaling vergoed else .overdrachtVanZaak) else none

/-- **Duikt de gestolen auto op nadat de verzekeraar betaalde, dan kiest de eigenaar: de auto of het geld.** Voor het wrak van een uitgebrande auto geldt dit lid niet. -/
theorem art7_958_lid3_gestolen (n : Nat) : let z : Zaakschade := { lot := .kwijt false, waarde := n, belang := n, som := n }
    z.naTerugvinden n true true true = some (.terugbetaling n) ∧ z.naTerugvinden n true true false = some .overdrachtVanZaak ∧ z.naTerugvinden n false true true = none ∧ z.naTerugvinden n true false true = none ∧
    { z with lot := .tenietgegaan }.naTerugvinden n true true true = none ∧ { z with lot := .soortVerloren }.naTerugvinden n true true true = none := by
  simp [Zaakschade.naTerugvinden]

/-! ## Kosten boven de som en geen winst (art. 7:959 en 7:960) -/

/-- Art. 7:959: wat de verzekeraar in totaal betaalt: de schade, de vergoeding van art. 7:957 (naar verhouding bij onderverzekering, lid 2) en de redelijke kosten om de schade vast te stellen, ook als het samen meer is dan de som. -/
@[artikel "7:959" 1, artikel "7:959" 2, artikel "7:958" 5]
def art7_959_totaal (uitkering beredding vaststelling : Nat) (vaststellingRedelijk : Bool) (som waarde : Nat) : Nat := uitkering + naarSom som waarde beredding + if vaststellingRedelijk then vaststelling else 0

/-- **De schade-expert en het bluswerk komen boven op de verzekerde som.** Wie voor de helft is verzekerd, krijgt het bluswerk voor de helft vergoed en de expert helemaal. -/
theorem art7_959_bovenSom : let z : Zaakschade := { lot := .tenietgegaan, waarde := 1000, belang := 1000, som := 1000 }; let totaal (z : Zaakschade) (r : Bool) := z.uitkering.map fun u => art7_959_totaal u 200 50 r z.som z.waarde
    totaal z true = some 1250 ∧ totaal z false = some 1200 ∧ totaal { z with som := 500 } true = some 650 ∧ totaal { z with som := 2000 } true = some 1250 := by decide

/-- Een taxatie van de waarde van een zaak (art. 7:960, tweede zin). -/
@[artikel "7:960"]
inductive Taxatie where
  | geen
  /-- "een aan een deskundige opgedragen beslissing" -/
  | doorDeskundige (vooraf : Bool)
  /-- "een beslissing van partijen". `volgensAdvies`: overeenkomstig het advies van een deskundige. -/
  | doorPartijen (vooraf volgensAdvies : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:960, tweede zin: staat de waarde door deze taxatie vast, zodat de eerste zin niet geldt? -/
@[artikel "7:960"]
def Taxatie.staatVast : Taxatie → Bool
  | .geen => false
  | .doorDeskundige v => v
  | .doorPartijen v a => v && a

/-- Art. 7:960: wat de verzekerde van een berekende vergoeding krijgt. `grens`: het hoogste bedrag waarmee hij niet "in een duidelijk voordeliger positie" raakt (open norm, lezing 10). -/
@[artikel "7:960"]
def Taxatie.vergoeding (t : Taxatie) (grens berekend : Nat) : Nat := if t.staatVast then berekend else min berekend grens

/-- **Van een brand mag niemand rijk worden, behalve als de waarde vooraf met een deskundige is vastgesteld.** Een bedrag dat partijen zelf bedachten of pas achteraf lieten taxeren, telt niet. -/
theorem art7_960_taxatie : [Taxatie.geen, .doorDeskundige true, .doorDeskundige false, .doorPartijen true true, .doorPartijen true false, .doorPartijen false true].map (·.vergoeding 100 150) = [100, 150, 100, 150, 100, 100] ∧ Taxatie.geen.vergoeding 100 80 = 80 := by decide

end Wetgeving.BurgerlijkWetboek
