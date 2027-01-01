import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PakketreisWijziging

/-!
# Burgerlijk Wetboek Boek 7, titel 7A, afdeling 4 tot en met 7: uitvoering, bijstand, insolventie, gekoppeld reisarrangement en slot (art. 7:510–7:513d)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Geen regel.** De inhoud van bijlage II bij Richtlijn (EU) 2015/2302 (7:513b lid 3) en van de verordeningen en verdragen van 7:510 lid 10 en 11 en 7:511 lid 4 en 8 staat hier niet; wat daaruit volgt, is invoer.

**Lezingen.**
1. *Zelf herstellen (7:510 lid 5).* "Onverminderd de uitzonderingen in lid 3": is herstel onmogelijk of onevenredig duur, dan bestaat dit recht niet, en blijven prijsverlaging en schadevergoeding over (lid 4). Andere lezing: de reiziger mag dan
   toch zelf herstellen op kosten van de organisator.
2. *Geen termijn nodig (7:510 lid 5 en 8).* De tweede zin van lid 5 (weigering of spoed) geldt ook voor het beëindigen van lid 8, dat over dezelfde termijn gaat. Andere lezing: voor lid 8 is altijd een termijn nodig. Lid 8 kent de
   uitzonderingen van lid 3 niet: ook als herstel onmogelijk is, kan de reiziger beëindigen.
3. *Repatriëring (7:510 lid 8).* "in de hier bedoelde gevallen": na het beëindigen, en als er geen alternatief is of de reiziger het terecht afwijst. Kon de organisator wel iets aanbieden maar liet hij dat na, dan is dit niet "geen alternatieve arrangementen kunnen
   worden aangeboden": de reiziger moet dan eerst beëindigen (lid 8, eerste zin) om te worden teruggebracht. Art. 7:511 geldt ook dan voor de non-conformiteit zelf. Andere lezing: nalaten staat gelijk met niet kunnen.
4. *Langere termijn (7:510 lid 10).* Geeft het passagiersrecht van de Unie meer dan drie nachten, dan geldt dat aantal in plaats van drie.
5. *Vooraf gemeld (7:510 lid 11).* De 48 uur vooraf geldt voor elke genoemde groep, ook voor de begeleider. Of iemand minderjarig is, bekijken wij op de dag waarop de reis begint, zoals bij art. 7:504.
6. *Voorzien of voorkomen (7:511 lid 2 onder b).* De non-conformiteit kon niet worden voorzien en ook niet worden voorkomen. Andere lezing: een van beide is genoeg.
7. *Verdragsgrenzen (7:511 lid 4).* Bij beide soorten verdragen gelden zowel de voorwaarden als het maximum. Andere lezing: bij een verdrag waarbij alleen Nederland partij is, alleen het maximum, omdat de tweede zin de voorwaarden niet noemt.
8. *Ongeldige beperking (7:511 lid 5 en 6).* Een beding dat te ver gaat, valt helemaal weg als de reiziger zich daarop beroept; het wordt niet teruggebracht tot driemaal de reissom. Het is vernietigbaar (art. 3:40 lid 2 met 7:513d).
9. *Begin van de twee jaar (7:511 lid 7).* De tekst zegt niet wanneer de verjaring begint. Lid 7 verkort alleen de termijn die bij bekendheid begint; het begin en de lange termijn blijven die van art. 3:310. Dat is
   de twintig jaar van lid 1, maar bij letsel en overlijden geldt lid 5: geen lange termijn, en voor een minderjarige begint de termijn pas als hij meerderjarig is. Andere lezingen: de twee jaar lopen vanaf het einde van de reis, of lid 7 komt geheel in de
   plaats van art. 3:310, zodat ook bij letsel en overlijden geen ruimer begin geldt.
10. *Buiten de Europese Economische Ruimte gevestigd (7:512 lid 3).* Zonder vestiging daarbinnen. De doorverkoper moet bewijzen dat de organisator aan alle genoemde artikelen voldoet. Andere lezing: per artikel.
11. *Overneming of terugbetaling (7:513a lid 1).* De organisator kiest. De repatriëring van lid 3 volgt uit "de in lid 1 bedoelde maatregelen" en geldt dus als de reis personenvervoer omvat. Andere lezing: altijd.
12. *Evenredig deel (7:513a lid 1 en 7:513b lid 1).* 7:513b gaat over "de reissom die hij ontvangt van de reiziger", dus over een evenredig deel van het ontvangen bedrag. Bij 7:513a nemen wij hetzelfde: lid 2 onder b laat de maatregelen de
    betaalde bedragen dekken. Van 500 euro aanbetaling op een reis van 1000 euro komt na vier van de tien dagen dus 300 euro terug. Andere lezingen: het betaalde min de prijs van het genoten deel (100 euro), of een deel van de hele reissom,
    ook als die nog niet is betaald (600 euro).
13. *Gekoppeld reisarrangement zonder de voorschriften (7:513b lid 4).* De handelaar die faciliteert, krijgt dan de plichten van de organisator uit 7:506 en 7:509 tot en met 7:513, ook voor diensten van anderen. Een verzuim van lid 5 heeft dat gevolg niet.

**Reikwijdte.** `Reiscombinatie.artikelGeldt` zegt welk artikel voor welke reis geldt. Een regel zonder reis als invoer gaat ervan uit dat zijn artikel geldt.

**Invoer.** Open normen: "redelijke termijn", "passend", "aanzienlijk", "onevenredig", "geschikt", "vergelijkbaar", "nalatig", "onverwijld".
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Gebreken (art. 7:511 en 7:513b lid 4) -/

/-- Schoot de uitvoering van dienst `d` tekort, en geldt art. 7:511 daarvoor? Bij een pakketreis onder de titel is dit de non-conformiteit van art. 7:500 onder m; bij een gekoppeld reisarrangement werkt het zo op grond van art. 7:513b lid 4. -/
@[artikel "7:511" 1, artikel "7:511" 2, artikel "7:513b" 4]
def Reiscombinatie.gebrek (r : Reiscombinatie) (nageleefd : Bool) (d : Reisdienst) (u : Reisuitvoering) : Bool := r.artikelGeldt nageleefd .a511 && r.reisdiensten.contains d && u != .goed

/-- **Bij een pakketreis onder de titel is een gebrek precies de non-conformiteit van art. 7:500.** -/
theorem art7_511_gebrek (r : Reiscombinatie) (b : Bool) (d : Reisdienst) (u : Reisuitvoering) (h : r.pakketOnderTitel = true) : r.gebrek b d u = art7_500_nonConformiteit r d u := by
  simp only [Reiscombinatie.pakketOnderTitel, Bool.and_eq_true] at h
  have e : (Reisartikel.a511 != .a513b) = true := rfl
  simp only [Reiscombinatie.gebrek, Reiscombinatie.artikelGeldt, art7_500_nonConformiteit, h.1, h.2, e, ite_true, Bool.true_and]

/-! ## Verantwoordelijk, melden en herstellen (art. 7:510 lid 1 tot en met 5) -/

/-- Art. 7:510 lid 1: is de organisator verantwoordelijk voor de uitvoering van deze dienst? Voor elke reisdienst van de pakketreis; wie haar verricht, maakt niet uit. Bij een gekoppeld reisarrangement is de handelaar die het faciliteert dat als hij de voorschriften niet naleefde (art. 7:513b lid 4). -/
@[artikel "7:510" 1, artikel "7:513b" 4]
def art7_510_lid1_verantwoordelijk (r : Reiscombinatie) (d : Reisdienst) (nageleefd : Bool := true) : Bool := r.artikelGeldt nageleefd .a510 && r.reisdiensten.contains d

/-- **De organisator staat in voor het hotel, ook als een ander het runt en hem niets is te verwijten.** Naar art. 6:75 zou een tekortkoming zonder schuld en zonder andere grond niet voor zijn rekening komen. Voor een dienst die geen reisdienst van dit pakket is, staat hij niet in. -/
theorem art7_510_lid1_ookAnderen :
    let hotel (v : Nat) : Reisdienst := { inhoud := .accommodatie false false, verlener := v }; let r (v : Nat) : Reiscombinatie := { voorbeeldExcursie with diensten := [hotel v, { inhoud := .toeristisch false }, { inhoud := .overig }] }
    art7_510_lid1_verantwoordelijk (r 1) (hotel 1) = true ∧ art7_510_lid1_verantwoordelijk (r 2) (hotel 2) = true ∧ ({} : Oorzaak).toerekenbaar = false ∧
    art7_510_lid1_verantwoordelijk (r 1) (hotel 2) = false ∧ art7_510_lid1_verantwoordelijk (r 1) { inhoud := .overig } = false ∧ art7_510_lid1_verantwoordelijk { r 1 with gronden := [] } (hotel 1) = false ∧
    art7_510_lid1_verantwoordelijk { r 1 with overnachting := false } (hotel 1) = false := by decide

/-- **Wie boekingen koppelt en de reiziger niet waarschuwt, staat in voor alle diensten uit het arrangement.** Volgde hij de voorschriften wel, dan niet. -/
theorem art7_513b_lid4_verantwoordelijk : ∀ d ∈ voorbeeldKoppeling.diensten, art7_510_lid1_verantwoordelijk voorbeeldKoppeling d false = true ∧ art7_510_lid1_verantwoordelijk voorbeeldKoppeling d true = false ∧ art7_510_lid1_verantwoordelijk voorbeeldReis d false = false := by decide

/-- **Wat de reiziger los bijboekt, hoort ook niet bij een gekoppeld arrangement.** Voor die excursie staat de handelaar niet in, ook niet als hij de voorschriften niet naleefde; voor het gekoppelde hotel wel. -/
theorem art7_513b_lid4_losseExcursie :
    let gids : Reisdienst := { inhoud := .toeristisch false, verlener := 3, contract := 7, los := true }; let hotel : Reisdienst := { inhoud := .accommodatie false false, verlener := 2, contract := 2 }
    let r : Reiscombinatie := { voorbeeldKoppeling with diensten := voorbeeldKoppeling.diensten ++ [gids] }
    art7_510_lid1_verantwoordelijk r gids false = false ∧ r.gebrek false gids .niet = false ∧ art7_510_lid1_verantwoordelijk r hotel false = true ∧ r.gebrek false hotel .niet = true := by decide

/-- Art. 7:510 lid 2: meldde de reiziger de non-conformiteit die hij tijdens de uitvoering constateerde? `onverwijld`: rekening houdend met de omstandigheden van het geval (oordeel). Wat er gebeurt als hij niet meldt, zegt dit lid niet. -/
@[artikel "7:510" 2]
def art7_510_lid2_gemeld (geconstateerd gemeld : Option Reistijdstip) (onverwijld : Bool) : Bool := geconstateerd.all fun c => gemeld.any (c ≤ ·) && onverwijld

/-- **Wie niets merkt, hoeft niets te melden; wie iets merkt, meldt het meteen.** -/
theorem art7_510_lid2_melden (m : Option Reistijdstip) (b : Bool) : art7_510_lid2_gemeld none m b = true ∧ art7_510_lid2_gemeld (some 5) none true = false ∧ art7_510_lid2_gemeld (some 5) (some 5) true = true ∧ art7_510_lid2_gemeld (some 5) (some 5) false = false ∧
    art7_510_lid2_gemeld (some 5) (some 4) true = false := ⟨rfl, by decide, by decide, by decide, by decide⟩

/-- Hoe het met het herstel van een non-conformiteit gaat (art. 7:510 lid 3 tot en met 5 en 8). -/
@[artikel "7:510" 3, artikel "7:510" 4, artikel "7:510" 5, artikel "7:510" 8]
structure Reisherstel where
  /-- Lid 3 onder a. -/
  onmogelijk : Bool := false
  /-- Lid 3 onder b: onevenredig hoge kosten, gelet op de mate van non-conformiteit en de waarde van de reisdiensten (oordeel). -/
  onevenredig : Bool := false
  /-- Lid 5: de organisator weigert te herstellen. -/
  geweigerd : Bool := false
  /-- Lid 5: de non-conformiteit moet onmiddellijk worden verholpen. -/
  spoed : Bool := false
  /-- Het einde van de termijn die de reiziger stelde. -/
  termijnTot : Option Reistijdstip := none
  termijnRedelijk : Bool := true
  hersteldOp : Option Reistijdstip := none
  deriving DecidableEq, Repr

/-- Art. 7:510 lid 3: moet de organisator herstellen? Niet als dat onmogelijk is "of" onevenredig duur. -/
@[artikel "7:510" 3]
def Reisherstel.moet (h : Reisherstel) : Bool := !(h.onmogelijk || h.onevenredig)

/-- Art. 7:510 lid 4: de organisator herstelt niet met een beroep op lid 3 (`beroep`). Is art. 7:511 dan op grond van dit lid van toepassing? -/
@[artikel "7:510" 4]
def Reisherstel.naarArt511 (h : Reisherstel) (beroep : Bool) : Bool := h.hersteldOp.isNone && beroep && !h.moet

/-- Art. 7:510 lid 5 en 8: is er op `op` niet op tijd hersteld? De redelijke termijn is om, of er is geen termijn nodig omdat de organisator weigert of het spoed heeft (lezing 2). -/
@[artikel "7:510" 5, artikel "7:510" 8]
def Reisherstel.uitgebleven (h : Reisherstel) (op : Reistijdstip) : Bool :=
  ((h.geweigerd || h.spoed) && !h.hersteldOp.any (· ≤ op)) || (h.termijnRedelijk && h.termijnTot.any fun t => decide (t < op) && !h.hersteldOp.any (· ≤ t))

/-- Art. 7:510 lid 5: wat krijgt de reiziger terug als hij op `op` zelf herstelt? Alleen "de nodige uitgaven" (lezing 1). -/
@[artikel "7:510" 5]
def Reisherstel.zelfHersteld (h : Reisherstel) (op : Reistijdstip) (uitgaven nodig : Nat) : Nat := if h.moet && h.uitgebleven op && !h.hersteldOp.any (· ≤ op) then min uitgaven nodig else 0

/-- **Eerst krijgt de organisator een redelijke termijn, daarna mag de reiziger het zelf oplossen en de nodige kosten terugvragen.** Weigert de organisator of heeft het spoed, dan hoeft die termijn niet. Is herstel onmogelijk of te duur, dan kan dit niet en geldt art. 7:511. -/
theorem art7_510_lid3tot5_herstel :
    let h : Reisherstel := { termijnTot := some 100 }
    h.zelfHersteld 101 900 700 = 700 ∧ h.zelfHersteld 101 500 700 = 500 ∧ h.zelfHersteld 100 900 700 = 0 ∧ ({ h with termijnRedelijk := false } : Reisherstel).zelfHersteld 101 900 700 = 0 ∧ ({} : Reisherstel).zelfHersteld 101 900 700 = 0 ∧
    ({ h with hersteldOp := some 100 } : Reisherstel).zelfHersteld 102 900 700 = 0 ∧ ({ h with hersteldOp := some 101 } : Reisherstel).zelfHersteld 101 900 700 = 0 ∧
    ({ geweigerd := true } : Reisherstel).zelfHersteld 1 900 700 = 700 ∧ ({ spoed := true } : Reisherstel).zelfHersteld 1 900 700 = 700 ∧ ({ spoed := true, hersteldOp := some 1 } : Reisherstel).zelfHersteld 1 900 700 = 0 ∧ ({ spoed := true, hersteldOp := some 1 } : Reisherstel).uitgebleven 1 = false ∧ ({ spoed := true, hersteldOp := some 2 } : Reisherstel).uitgebleven 1 = true ∧
    (∀ g ∈ [({ onmogelijk := true, geweigerd := true } : Reisherstel), { onevenredig := true, geweigerd := true }], g.moet = false ∧ g.zelfHersteld 1 900 700 = 0 ∧ g.naarArt511 true = true ∧ g.naarArt511 false = false) ∧
    h.moet = true ∧ h.naarArt511 true = false ∧ ({ onmogelijk := true, hersteldOp := some 1 } : Reisherstel).naarArt511 true = false := by decide

/-! ## Alternatieven en beëindigen (art. 7:510 lid 6 tot en met 8) -/

/-- De kwaliteit van een alternatief, vergeleken met de overeenkomst. -/
@[artikel "7:510" 6]
inductive Reiskwaliteit where
  | lager
  | gelijkwaardig
  | hoger
  deriving DecidableEq, Repr

/-- Een alternatief arrangement (art. 7:510 lid 6 en 7). Bedragen in centen. -/
@[artikel "7:510" 6, artikel "7:510" 7]
structure Reisalternatief where
  /-- Geschikt om de pakketreis voort te zetten (oordeel). -/
  geschikt : Bool := true
  kwaliteit : Reiskwaliteit := .gelijkwaardig
  /-- Gelijkwaardige of hogere kwaliteit was mogelijk. -/
  beterMogelijk : Bool := true
  /-- Bijkomende kosten voor de reiziger. -/
  meerkosten : Nat := 0
  /-- Vergelijkbaar met wat was afgesproken (oordeel). -/
  vergelijkbaar : Bool := true
  /-- De toegekende prijsverlaging. -/
  toegekend : Nat := 0
  /-- Wat bij de lagere kwaliteit een passende prijsverlaging is (oordeel). -/
  passend : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:510 lid 6, tweede zin: de prijsverlaging waar de reiziger recht op heeft: alleen bij lagere kwaliteit. -/
@[artikel "7:510" 6]
def Reisalternatief.verlaging (a : Reisalternatief) : Nat := if a.kwaliteit == .lager then a.passend else 0

/-- Art. 7:510 lid 6: is dit een goed aanbod? -/
@[artikel "7:510" 6]
def Reisalternatief.voldoet (a : Reisalternatief) : Bool := a.geschikt && a.meerkosten == 0 && (a.kwaliteit != .lager || !a.beterMogelijk) && decide (a.verlaging ≤ a.toegekend)

/-- Art. 7:510 lid 7: mag de reiziger het afwijzen? "slechts" als het niet vergelijkbaar is of de prijsverlaging ontoereikend. -/
@[artikel "7:510" 7]
def Reisalternatief.magAfwijzen (a : Reisalternatief) : Bool := !a.vergelijkbaar || decide (a.toegekend < a.verlaging)

/-- Hoe het met alternatieven staat (art. 7:510 lid 6 en 8). -/
@[artikel "7:510" 6, artikel "7:510" 8]
inductive Alternatiefstand where
  /-- Er valt geen aanzienlijk deel van de diensten weg. Ook de terugkeer naar de plaats van vertrek hoort bij de diensten. -/
  | nietNodig
  /-- Er kan geen geschikt alternatief worden aangeboden. -/
  | geenMogelijk
  /-- Het kon wel, maar de organisator deed het niet. -/
  | nagelaten
  | aangeboden (a : Reisalternatief) (afgewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:510 lid 6: deed de organisator wat hij moest? -/
@[artikel "7:510" 6]
def Alternatiefstand.voldoet : Alternatiefstand → Bool
  | .nietNodig | .geenMogelijk => true
  | .nagelaten => false
  | .aangeboden a _ => a.voldoet

/-- Art. 7:510 lid 8, tweede zin: er kan geen alternatief worden aangeboden, of de reiziger wijst het "overeenkomstig lid 7" af. Dan is er recht op prijsverlaging of schadevergoeding (art. 7:511), ook als de overeenkomst doorloopt. -/
@[artikel "7:510" 8]
def Alternatiefstand.rechtZonderEinde : Alternatiefstand → Bool
  | .geenMogelijk => true
  | .aangeboden a afgewezen => afgewezen && a.magAfwijzen
  | .nietNodig | .nagelaten => false

/-- **Is het hotel overboekt, dan zorgt de organisator voor een even goed hotel, zonder bijbetaling.** Minder goed mag alleen als het niet anders kan, en dan met korting. De reiziger mag niet weigeren omdat hij er geen zin in heeft. -/
theorem art7_510_lid6en7_alternatief :
    let minder : Reisalternatief := { kwaliteit := .lager, beterMogelijk := false, toegekend := 200, passend := 200 }; let stand (a : Reisalternatief) (b : Bool) : Bool := (Alternatiefstand.aangeboden a b).rechtZonderEinde
    ({} : Reisalternatief).voldoet = true ∧ ({ kwaliteit := .hoger, passend := 200 } : Reisalternatief).voldoet = true ∧ minder.voldoet = true ∧ ({ minder with beterMogelijk := true } : Reisalternatief).voldoet = false ∧ ({ minder with toegekend := 199 } : Reisalternatief).voldoet = false ∧
    ({ meerkosten := 1 } : Reisalternatief).voldoet = false ∧ ({ geschikt := false } : Reisalternatief).voldoet = false ∧ minder.magAfwijzen = false ∧ ({ minder with toegekend := 199 } : Reisalternatief).magAfwijzen = true ∧ ({ vergelijkbaar := false } : Reisalternatief).magAfwijzen = true ∧
    ({ passend := 200 } : Reisalternatief).magAfwijzen = false ∧ stand { vergelijkbaar := false } true = true ∧ stand { vergelijkbaar := false } false = false ∧ stand {} true = false ∧
    [Alternatiefstand.nietNodig, .geenMogelijk, .nagelaten, .aangeboden {} false, .aangeboden { geschikt := false } false].map (·.voldoet) = [true, true, false, true, false] ∧
    [Alternatiefstand.nietNodig, .geenMogelijk, .nagelaten].map (·.rechtZonderEinde) = [false, true, false] := by decide

/-- Art. 7:510 lid 8, eerste zin: kan de reiziger op `op` zonder beëindigingsvergoeding beëindigen? De non-conformiteit heeft aanzienlijke gevolgen voor de uitvoering (oordeel) en is niet op tijd verholpen (lezing 2). -/
@[artikel "7:510" 8]
def Reisherstel.magBeeindigen (h : Reisherstel) (aanzienlijk : Bool) (op : Reistijdstip) : Bool := aanzienlijk && h.uitgebleven op

/-- Art. 7:510 lid 8, derde zin: moet de organisator de reiziger ook terugbrengen (lezing 3)? Alleen als art. 7:510 voor deze reis geldt. -/
@[artikel "7:510" 8, artikel "7:513b" 4]
def art7_510_lid8_moetTerugbrengen (r : Reiscombinatie) (beeindigd : Bool) (s : Alternatiefstand) (nageleefd : Bool := true) : Bool := r.artikelGeldt nageleefd .a510 && r.heeft .vervoer && (beeindigd || s.rechtZonderEinde)

/-- Hoe de reiziger is teruggebracht (art. 7:510 lid 8, derde zin). -/
@[artikel "7:510" 8]
structure Terugbrenging where
  plaats : Terugbrengplaats := .plaatsVanVertrek
  onverwijld : Bool := true
  gelijkwaardigVervoer : Bool := true
  meerkosten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:510 lid 8, derde zin: onverwijlde repatriëring, met gelijkwaardig vervoer en zonder bijkomende kosten? -/
@[artikel "7:510" 8]
def Terugbrenging.voldoet (t : Terugbrenging) : Bool := t.plaats.repatriering && t.onverwijld && t.gelijkwaardigVervoer && t.meerkosten == 0

/-- **Blijft een ernstig gebrek bestaan, dan mag de reiziger naar huis, op kosten van de organisator.** Dat kan ook als herstel onmogelijk is, maar niet voor een kleinigheid of voordat de termijn om is. Te laat herstellen neemt het recht niet weg. Zat er geen vervoer in de reis,
dan regelt de reiziger dat zelf. -/
theorem art7_510_lid8_naarHuis :
    let h : Reisherstel := { termijnTot := some 100 }; let vlucht : Reiscombinatie := { voorbeeldReis with gronden := [.term true true] }
    h.magBeeindigen true 101 = true ∧ h.magBeeindigen true 100 = false ∧ h.magBeeindigen false 101 = false ∧ ({ h with onmogelijk := true } : Reisherstel).magBeeindigen true 101 = true ∧ ({ h with hersteldOp := some 100 } : Reisherstel).magBeeindigen true 101 = false ∧
    ({ h with hersteldOp := some 101 } : Reisherstel).magBeeindigen true 102 = true ∧ ({ geweigerd := true } : Reisherstel).magBeeindigen true 1 = true ∧
    art7_510_lid8_moetTerugbrengen vlucht true .nietNodig = true ∧ art7_510_lid8_moetTerugbrengen vlucht false .geenMogelijk = true ∧ art7_510_lid8_moetTerugbrengen vlucht false .nietNodig = false ∧ art7_510_lid8_moetTerugbrengen voorbeeldExcursie true .geenMogelijk = false ∧
    ({} : Terugbrenging).voldoet = true ∧ (∀ t ∈ [({ plaats := .andere false } : Terugbrenging), { onverwijld := false }, { gelijkwaardigVervoer := false }, { meerkosten := 1 }], t.voldoet = false) := by decide

/-- **Wie vlucht en hotel helemaal los boekte, kan niemand vragen hem thuis te brengen.** Bij een gekoppeld reisarrangement kan dat alleen als de handelaar de voorschriften niet naleefde. Hoort de vlucht niet bij het pakket, dan hoeft de organisator hem ook niet terug te brengen. -/
theorem art7_510_lid8_reikwijdte (b : Bool) :
    art7_510_lid8_moetTerugbrengen voorbeeldReis true .geenMogelijk b = false ∧ art7_510_lid8_moetTerugbrengen voorbeeldKoppeling true .nietNodig false = true ∧ art7_510_lid8_moetTerugbrengen voorbeeldKoppeling true .nietNodig true = false ∧
    art7_510_lid8_moetTerugbrengen { voorbeeldExcursie with diensten := voorbeeldExcursie.diensten ++ [{ inhoud := .personenvervoer, contract := 7, los := true }] } true .geenMogelijk b = false := by cases b <;> decide

/-- **Voor een los geboekte excursie staat de organisator niet in.** Zij hoort niet bij de pakketreis, dus art. 7:510 en 7:511 gaan er niet over. Het hotel uit het pakket blijft er wel onder vallen. -/
theorem art7_510_511_losseExcursie :
    let gids : Reisdienst := { inhoud := .toeristisch false, contract := 7, los := true }; let r : Reiscombinatie := { voorbeeldExcursie with diensten := voorbeeldExcursie.diensten ++ [gids] }
    art7_510_lid1_verantwoordelijk r gids = false ∧ r.gebrek true gids .niet = false ∧ art7_510_lid1_verantwoordelijk r { inhoud := .accommodatie false false } = true ∧ r.gebrek true { inhoud := .accommodatie false false } .niet = true := by decide

/-! ## Gestrand (art. 7:510 lid 9 tot en met 11) -/

/-- Een reiziger die niet naar huis kan (art. 7:510 lid 9 en 11). -/
@[artikel "7:510" 9, artikel "7:510" 11]
structure Gestrande where
  geboren : Datum
  /-- Een persoon met beperkte mobiliteit in de zin van art. 2 onder a van Verordening (EG) nr. 1107/2006. -/
  beperkteMobiliteit : Bool := false
  /-- Hij begeleidt zo iemand. -/
  begeleidt : Bool := false
  zwanger : Bool := false
  /-- Hij reist alleen; dat telt bij een minderjarige. -/
  alleen : Bool := false
  /-- Hij heeft specifieke medische bijstand nodig. -/
  medisch : Bool := false
  /-- Wanneer de organisator van zijn bijzondere behoeften hoorde. -/
  gemeldOp : Option Reistijdstip := none
  deriving DecidableEq, Repr

/-- Art. 7:510 lid 11: geldt de grens van drie nachten niet voor hem? De organisator moet het "ten minste achtenveertig uur voor het begin" hebben gehoord (lezing 5). -/
@[artikel "7:510" 11]
def Gestrande.zonderGrens (g : Gestrande) (begin : Reistijdstip) : Bool :=
  (g.beperkteMobiliteit || g.begeleidt || g.zwanger || (g.alleen && art7_500_minderjarig g.geboren (Kalender.datumVan (reisdag begin))) || g.medisch) && g.gemeldOp.any fun t => decide (t + reisuren 48 ≤ begin)

/-- Art. 7:510 lid 9 tot en met 11: hoeveel van de `nodig` nachten betaalt de organisator, als de terugkeer door `o` niet lukt? Ten hoogste drie, of het hogere aantal uit het passagiersrecht van de Unie (`unie`). `none`: er zijn geen onvermijdbare en buitengewone omstandigheden, en
deze leden zeggen er niets over. -/
@[artikel "7:510" 9, artikel "7:510" 10, artikel "7:510" 11]
def Gestrande.nachten (g : Gestrande) (o : Reisomstandigheid) (begin : Reistijdstip) (nodig : Nat) (unie : Option Nat := none) : Option Nat :=
  if !o.onvermijdbaarEnBuitengewoon then none else some (if g.zonderGrens begin then nodig else min nodig (max 3 (unie.getD 0)))

/-- Art. 7:510 lid 9: is de kamer goed genoeg? "indien mogelijk van een gelijkwaardige categorie". -/
@[artikel "7:510" 9]
def art7_510_lid9_kamer (gelijkwaardig mogelijk : Bool) : Bool := gelijkwaardig || !mogelijk

/-- **Wie door een aswolk vastzit, krijgt hoogstens drie nachten betaald.** Wie zwanger is, slecht ter been, ziek of als kind alleen reist, krijgt alle nachten, net als een begeleider, als de organisator het 48 uur van tevoren wist. Geeft het Europese passagiersrecht meer nachten, dan
gelden die. -/
theorem art7_510_lid9tot11_nachten :
    let b := reistijdstip (Datum.nr ⟨2026, 7, 1⟩) 12; let v := some (reistijdstip (Datum.nr ⟨2026, 6, 29⟩) 12); let g : Gestrande := { geboren := ⟨1980, 1, 1⟩, gemeldOp := v }
    g.nachten {} b 8 = some 3 ∧ g.nachten {} b 2 = some 2 ∧ g.nachten {} b 8 (some 5) = some 5 ∧ g.nachten {} b 8 (some 1) = some 3 ∧ g.nachten { nietTeVermijden := false } b 8 = none ∧
    (∀ x ∈ [{ g with beperkteMobiliteit := true }, { g with begeleidt := true }, { g with zwanger := true }, { g with medisch := true }, { g with alleen := true, geboren := ⟨2008, 7, 2⟩ }],
      x.nachten {} b 8 = some 8 ∧ ({ x with gemeldOp := none } : Gestrande).nachten {} b 8 = some 3 ∧ ({ x with gemeldOp := v.map (· + 1) } : Gestrande).nachten {} b 8 = some 3) ∧
    ({ g with alleen := true, geboren := ⟨2008, 7, 1⟩ } : Gestrande).nachten {} b 8 = some 3 ∧ ({ g with geboren := ⟨2008, 7, 2⟩ } : Gestrande).nachten {} b 8 = some 3 ∧
    art7_510_lid9_kamer true true = true ∧ art7_510_lid9_kamer false true = false ∧ art7_510_lid9_kamer false false = true := by decide +kernel

/-! ## Prijsverlaging en schadevergoeding (art. 7:511) -/

/-- Waardoor een reisdienst niet of niet goed is uitgevoerd (art. 7:511 lid 1 en 2). -/
@[artikel "7:511" 1, artikel "7:511" 2]
inductive Reisoorzaak where
  /-- Toe te rekenen aan de reiziger (lid 1), te wijten aan de reiziger (lid 2 onder a). -/
  | reiziger
  /-- Lid 2 onder b: een derde. `betrokken`: bij de uitvoering van de reisdiensten, zoals het hotel; `teVoorzien` en `teVoorkomen`: dat had gekund. -/
  | derde (betrokken teVoorzien teVoorkomen : Bool)
  /-- Lid 2 onder c. -/
  | omstandigheid (o : Reisomstandigheid)
  | andere
  deriving DecidableEq, Repr

/-- Art. 7:511 lid 2 onder a, b en c: neemt deze oorzaak de schadevergoeding weg (lezing 6)? -/
@[artikel "7:511" 2]
def Reisoorzaak.bevrijdt : Reisoorzaak → Bool
  | .reiziger => true
  | .derde b v k => !b && !v && !k
  | .omstandigheid o => o.onvermijdbaarEnBuitengewoon
  | .andere => false

/-- Een periode waarin een reisdienst niet deugde (art. 7:511 lid 1). -/
@[artikel "7:511" 1]
structure Reisperiode where
  dienst : Reisdienst
  uitvoering : Reisuitvoering := .nietGoed
  /-- De passende prijsverlaging voor deze periode (oordeel). -/
  passend : Nat
  /-- De oorzaak die de organisator bewees; `none`: geen. -/
  bewezen : Option Reisoorzaak := none
  deriving DecidableEq, Repr

/-- Art. 7:511 lid 1: de prijsverlaging voor alle perioden samen. Alleen als de organisator bewijst dat het aan de reiziger lag, is er geen. `nageleefd` telt alleen bij een gekoppeld reisarrangement (art. 7:513b lid 4). -/
@[artikel "7:511" 1]
def art7_511_lid1_verlaging (r : Reiscombinatie) (perioden : List Reisperiode) (nageleefd : Bool := true) : Nat :=
  ((perioden.filter fun p => r.gebrek nageleefd p.dienst p.uitvoering && p.bewezen != some .reiziger).map (·.passend)).sum

/-- Welke partij aan een verdrag is gebonden (art. 7:511 lid 4). -/
@[artikel "7:511" 4]
inductive Verdragspartij where
  | europeseUnie
  /-- Nederland wel, de Unie niet. -/
  | alleenNederland
  | geenVanBeide
  deriving DecidableEq, Repr

/-- Wat een internationaal verdrag over de schadevergoeding van een dienstverlener zegt (art. 7:511 lid 4). -/
@[artikel "7:511" 4]
structure Verdragsgrens where
  partij : Verdragspartij := .europeseUnie
  /-- Het gaat over een dienstverlener die een reisdienst uit deze pakketreis verleent. -/
  overReisdienst : Bool := true
  /-- Onder de voorwaarden van het verdrag moet die dienstverlener vergoeden. -/
  voorwaarden : Bool := true
  /-- Het hoogste bedrag volgens het verdrag. -/
  maximum : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:511 lid 4: wat blijft er van de schadevergoeding over door deze grens? Zij geldt "ook voor de organisator" (lezing 7). -/
@[artikel "7:511" 4]
def Verdragsgrens.toepassen (v : Verdragsgrens) (bedrag : Nat) : Nat :=
  if v.partij == .geenVanBeide || !v.overReisdienst then bedrag else if !v.voorwaarden then 0 else v.maximum.elim bedrag (min bedrag)

/-- Schade van de reiziger (art. 7:511 lid 2 tot en met 6). Letsel en andere schade zijn aparte posten. -/
@[artikel "7:511" 2, artikel "7:511" 4, artikel "7:511" 5, artikel "7:511" 6]
structure Reisschade where
  dienst : Reisdienst
  uitvoering : Reisuitvoering := .nietGoed
  /-- De passende vergoeding, in centen (oordeel). -/
  bedrag : Nat
  /-- De oorzaak die de organisator aantoonde; `none`: geen. -/
  aangetoond : Option Reisoorzaak := none
  verdragen : List Verdragsgrens := []
  /-- Lid 5 onder a: persoonlijk letsel van de reiziger. -/
  letsel : Bool := false
  /-- Lid 5 onder b: veroorzaakt door opzettelijk of nalatig handelen van de organisator. -/
  opzetOfNalatig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:511 lid 5 en 6: mag de organisator deze aansprakelijkheid in de overeenkomst tot `maximum` beperken? 0 is uitsluiten. Bij letsel, opzet of nalatigheid nooit, anders tot ten minste driemaal de reissom. -/
@[artikel "7:511" 5, artikel "7:511" 6]
def Reisschade.magBeperken (s : Reisschade) (reissom maximum : Nat) : Bool := !s.letsel && !s.opzetOfNalatig && decide (3 * reissom ≤ maximum)

/-- Art. 7:511 lid 2 onder a tot en met c, 4, 5 en 6: de schadevergoeding, als er een grond voor is (`grond`). Een ongeldig beding telt niet mee als de reiziger zich daarop beroept (lezing 8). -/
@[artikel "7:511" 2, artikel "7:511" 4, artikel "7:511" 5, artikel "7:511" 6]
def Reisschade.vergoedingAls (s : Reisschade) (grond : Bool) (reissom : Nat) (beding : Option Nat := none) : Nat :=
  if !grond || s.aangetoond.any (·.bevrijdt) then 0 else
    let n := s.verdragen.foldl (fun b v => v.toepassen b) s.bedrag
    (beding.filter (s.magBeperken reissom)).elim n (min n)

/-- Art. 7:511 lid 2: de schadevergoeding als gevolg van non-conformiteit bij reis `r`. `nageleefd` telt alleen bij een gekoppeld reisarrangement (art. 7:513b lid 4). -/
@[artikel "7:511" 2]
def Reisschade.vergoeding (s : Reisschade) (r : Reiscombinatie) (reissom : Nat) (beding : Option Nat := none) (nageleefd : Bool := true) : Nat := s.vergoedingAls (r.gebrek nageleefd s.dienst s.uitvoering) reissom beding

/-- Art. 7:511 lid 3: is de schadevergoeding onverwijld uitbetaald? -/
@[artikel "7:511" 3]
def art7_511_lid3_voldaan (vergoeding betaald : Nat) (onverwijld : Bool) : Bool := vergoeding == 0 || (decide (vergoeding ≤ betaald) && onverwijld)

/-- Het hotel uit `voorbeeldExcursie`. -/
def voorbeeldHotel : Reisdienst := { inhoud := .accommodatie false false }

/-- **Bij overmacht krijgt de reiziger wel korting, maar geen schadevergoeding.** Alleen als de organisator bewijst dat het aan de reiziger zelf lag, vervalt ook de korting. Een fout van het hotel is geen fout van een buitenstaander. -/
theorem art7_511_lid1en2_oorzaak :
    let k (o : Option Reisoorzaak) : Nat := art7_511_lid1_verlaging voorbeeldExcursie [{ dienst := voorbeeldHotel, passend := 100, bewezen := o }]
    let s (o : Option Reisoorzaak) : Nat := ({ dienst := voorbeeldHotel, bedrag := 500, aangetoond := o } : Reisschade).vergoeding voorbeeldExcursie 1000
    k none = 100 ∧ s none = 500 ∧ k (some .reiziger) = 0 ∧ s (some .reiziger) = 0 ∧ k (some (.omstandigheid {})) = 100 ∧ s (some (.omstandigheid {})) = 0 ∧ s (some (.omstandigheid { nietTeVermijden := false })) = 500 ∧
    k (some (.derde false false false)) = 100 ∧ s (some (.derde false false false)) = 0 ∧ s (some (.derde true false false)) = 500 ∧ s (some (.derde false true false)) = 500 ∧ s (some (.derde false false true)) = 500 ∧ s (some .andere) = 500 := by decide

/-- **Voor elke periode waarin het niet deugde, gaat er iets van de prijs af.** Voor een goed uitgevoerde dienst, buiten een pakketreis en bij een dagtocht waarvoor de titel niet geldt, niet. -/
theorem art7_511_lid1_perioden :
    let p (u : Reisuitvoering) (n : Nat) : Reisperiode := { dienst := voorbeeldHotel, uitvoering := u, passend := n }
    art7_511_lid1_verlaging voorbeeldExcursie [p .nietGoed 100, p .goed 50, p .niet 30] = 130 ∧ art7_511_lid1_verlaging { voorbeeldExcursie with gronden := [] } [p .niet 30] = 0 ∧
    ({ dienst := voorbeeldHotel, uitvoering := .goed, bedrag := 500 } : Reisschade).vergoeding voorbeeldExcursie 1000 = 0 ∧
    art7_511_lid1_verlaging { voorbeeldExcursie with overnachting := false } [p .niet 30] = 0 ∧ ({ dienst := voorbeeldHotel, bedrag := 500 } : Reisschade).vergoeding { voorbeeldExcursie with overnachting := false } 1000 = 0 := by decide

/-- **De organisator mag zijn aansprakelijkheid beperken tot driemaal de reissom, maar niet voor letsel en niet voor zijn eigen nalatigheid.** Een lagere grens telt helemaal niet. -/
theorem art7_511_lid5en6_beperken :
    let s : Reisschade := { dienst := voorbeeldHotel, bedrag := 9000 }; let v (s : Reisschade) (b : Option Nat) : Nat := s.vergoeding voorbeeldExcursie 1000 b
    v s (some 3000) = 3000 ∧ v s (some 2999) = 9000 ∧ v s (some 0) = 9000 ∧ v s none = 9000 ∧ v { s with bedrag := 800 } (some 3000) = 800 ∧ v { s with letsel := true } (some 3000) = 9000 ∧ v { s with opzetOfNalatig := true } (some 3000) = 9000 := by decide

/-- **De grens uit een vervoersverdrag geldt ook voor de organisator, zelfs bij letsel.** Lid 5 verbiedt een beding, geen verdrag ("onverminderd lid 4"). Het maakt niet uit of de Unie of alleen Nederland partij is. -/
theorem art7_511_lid4_verdrag :
    let s (g : List Verdragsgrens) : Nat := ({ dienst := voorbeeldHotel, bedrag := 9000, letsel := true, verdragen := g } : Reisschade).vergoeding voorbeeldExcursie 1000
    s [{ maximum := some 4000 }] = 4000 ∧ s [{ maximum := some 4000, partij := .alleenNederland }] = 4000 ∧ s [{ maximum := some 4000, partij := .geenVanBeide }] = 9000 ∧ s [{ maximum := some 4000, overReisdienst := false }] = 9000 ∧ s [{ voorwaarden := false }] = 0 ∧
    s [{ maximum := some 9900 }] = 9000 ∧ s [{}] = 9000 ∧ s [{ maximum := some 4000 }, { maximum := some 3000 }] = 3000 ∧
    art7_511_lid3_voldaan 500 500 true = true ∧ art7_511_lid3_voldaan 500 499 true = false ∧ art7_511_lid3_voldaan 500 500 false = false ∧ art7_511_lid3_voldaan 0 0 false = true := by decide

/-- Art. 7:508 lid 5, laatste zin: de schadevergoeding als de reiziger wegens een ingrijpende wijziging beëindigt. Art. 7:511 lid 2 tot en met 9 geldt overeenkomstig; lid 1, de prijsverlaging, niet. -/
@[artikel "7:508" 5, artikel "7:511" 2]
def Reiswijzigingsvoorstel.schadevergoeding (v : Reiswijzigingsvoorstel) (keuze : Wijzigingskeuze) (op : Reistijdstip) (vervangingAanvaard : Bool) (s : Reisschade) (reissom : Nat) (beding : Option Nat := none) : Nat :=
  s.vergoedingAls (v.terug keuze op vervangingAanvaard []).isSome reissom beding

/-- **Wijzigt de organisator de reis ingrijpend en ziet de reiziger ervan af, dan krijgt hij ook zijn schade vergoed.** Niet als de wijziging door overmacht kwam, en niet als hij de wijziging of een vervangende reis aanvaardt. -/
theorem art7_508_lid5_schade :
    let s : Reisschade := { dienst := voorbeeldHotel, bedrag := 9000 }; let v (k : Wijzigingskeuze) (b : Bool) (s : Reisschade) : Nat := voorbeeldVoorstel.schadevergoeding k (reistijdstip 55) b s 1000 (some 3000)
    v .beeindigen false s = 3000 ∧ v .beeindigen true s = 0 ∧ v .aanvaarden false s = 0 ∧ v .beeindigen false { s with aangetoond := some (.omstandigheid {}) } = 0 := by decide +kernel

/-! ### Verjaring en verrekening (art. 7:511 lid 7 tot en met 9) -/

/-- Art. 7:511 lid 7: de laatste dag voor de vordering tot schadevergoeding: twee jaar. Het begin en de lange termijn zijn die van art. 3:310 lid 1, en bij schade door letsel of overlijden die van lid 5 (lezing 9). `meerderjarigOp`: in dat geval, bij een benadeelde die minderjarig was toen hij ervan wist. -/
@[artikel "7:511" 7, artikel "3:310" 1, artikel "3:310" 5]
def art7_511_lid7_laatsteDag (bekend : Option Dag) (gebeurtenis : Dag) (letselOfOverlijden : Bool := false) (meerderjarigOp : Option Dag := none) : Option Dag :=
  let v : Vordering := if letselOfOverlijden then .letselschade bekend meerderjarigOp else .schade bekend gebeurtenis
  eersteTermijn (v.korteTermijn.map ({ · with jaren := 2 })) v.langeTermijn

/-- **Na twee jaar is de schadevergoeding verjaard, terwijl elke andere schadevordering vijf jaar heeft.** Voor prijsverlaging noemt lid 7 geen termijn. -/
theorem art7_511_lid7_verjaring :
    let d := Datum.nr ⟨2026, 7, 14⟩
    art7_511_lid7_laatsteDag (some d) d = some (Datum.nr ⟨2028, 7, 14⟩) ∧ (Vordering.schade (some d) d).laatsteDag = some (Datum.nr ⟨2031, 7, 14⟩) ∧ art7_511_lid7_laatsteDag none d = some (Datum.nr ⟨2046, 7, 14⟩) ∧
    art7_511_lid7_laatsteDag (some (Datum.nr ⟨2026, 2, 28⟩)) d = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- **Wie pas na dertig jaar merkt dat hij op reis letsel opliep, is nog op tijd.** Dat geldt ook voor schade door een overlijden, want het is de regel van art. 3:310 lid 5, met twee jaar in plaats van vijf. Bij andere schade is het na twintig jaar voorbij. Een kind dat gewond raakt, heeft twee jaar vanaf zijn achttiende verjaardag; weet hij het pas later, dan vanaf dat moment. -/
theorem art7_511_lid7_letsel :
    let d := Datum.nr ⟨2026, 7, 14⟩; let laat := Datum.nr ⟨2056, 7, 14⟩; let achttien := Datum.nr ⟨2030, 3, 1⟩
    art7_511_lid7_laatsteDag (some laat) d true = some (Datum.nr ⟨2058, 7, 14⟩) ∧ art7_511_lid7_laatsteDag (some laat) d = some (Datum.nr ⟨2046, 7, 14⟩) ∧ art7_511_lid7_laatsteDag none d true = none ∧
    art7_511_lid7_laatsteDag (some d) d true = some (Datum.nr ⟨2028, 7, 14⟩) ∧ art7_511_lid7_laatsteDag (some d) d true (some achttien) = some (Datum.nr ⟨2032, 3, 1⟩) ∧
    art7_511_lid7_laatsteDag (some laat) d true (some achttien) = some (Datum.nr ⟨2058, 7, 14⟩) ∧ (Vordering.letselschade (some laat) none).laatsteDag = some (Datum.nr ⟨2061, 7, 14⟩) := by decide +kernel

/-- De regelingen die naast deze titel blijven gelden (art. 7:511 lid 8). -/
@[artikel "7:511" 8]
inductive Passagiersregeling where
  /-- Verordening (EG) nr. 261/2004: instapweigering, annulering en langdurige vertraging van vluchten. -/ | luchtvaart
  /-- Verordening (EG) nr. 1371/2007: treinverkeer. Zij is op 7 juni 2023 ingetrokken; een verwijzing geldt als een naar Verordening (EU) 2021/782 (art. 40 daarvan). -/ | trein
  /-- Verordening (EG) nr. 392/2009: ongevallen op zee. -/ | ongevalOpZee
  /-- Verordening (EU) nr. 1177/2010: reizen over zee of binnenwateren. -/ | schip
  /-- Verordening (EU) nr. 181/2011: autobus en touringcar. -/ | bus
  /-- "en internationale verdragen". -/ | verdrag
  /-- Iets anders, zoals een uitkering van de eigen reisverzekering. -/ | overig
  deriving DecidableEq, Repr

/-- Art. 7:511 lid 8 en 9: hoort wat de reiziger hieruit kreeg bij de verrekening? -/
@[artikel "7:511" 8, artikel "7:511" 9]
def Passagiersregeling.telt (p : Passagiersregeling) : Bool := p != .overig

/-- Art. 7:511 lid 8 en 9: wat kan de reiziger nog vorderen op grond van de titel, na wat hij uit de andere regelingen kreeg? -/
@[artikel "7:511" 8, artikel "7:511" 9]
def art7_511_lid9_nog (aanspraak : Nat) (gekregen : List (Passagiersregeling × Nat)) : Nat := aanspraak - ((gekregen.filter (·.1.telt)).map (·.2)).sum

/-- Art. 7:511 lid 9, andersom: wat kan de reiziger nog vorderen op grond van een andere regeling, na wat hij uit hoofde van de titel kreeg? "met elkaar verrekend" werkt naar beide kanten. Over iets dat geen verordening of verdrag van lid 8 is, zegt dit lid niets. -/
@[artikel "7:511" 8, artikel "7:511" 9]
def Passagiersregeling.nog (p : Passagiersregeling) (aanspraak uitTitel : Nat) : Nat := if p.telt then aanspraak - uitTitel else aanspraak

/-- **De reiziger mag kiezen waar hij begint, maar krijgt niet dubbel.** Bij elke verordening en elk verdrag van lid 8 heeft hij samen steeds het hoogste van de twee, of hij nu eerst de vervoerder of eerst de organisator aanspreekt. Een uitkering van zijn eigen verzekering telt hier niet mee. -/
theorem art7_511_lid9_nietDubbel (titel ander : Nat) :
    (∀ p : Passagiersregeling, p.telt = true → ander + art7_511_lid9_nog titel [(p, ander)] = max titel ander ∧ titel + p.nog ander titel = max titel ander) ∧
    art7_511_lid9_nog titel [(.overig, ander)] = titel ∧ Passagiersregeling.overig.nog ander titel = ander ∧
    art7_511_lid9_nog 1000 [(.luchtvaart, 250), (.trein, 1), (.ongevalOpZee, 2), (.schip, 3), (.bus, 4), (.verdrag, 5), (.overig, 600)] = 735 := by
  refine ⟨fun p h => ?_, by simp [art7_511_lid9_nog, Passagiersregeling.telt], rfl, by decide⟩
  have a : art7_511_lid9_nog titel [(p, ander)] = titel - ander := by simp [art7_511_lid9_nog, h]
  have b : p.nog ander titel = ander - titel := by simp [Passagiersregeling.nog, h]
  rw [a, b]; omega

/-! ## De doorverkoper (art. 7:512) -/

/-- Art. 7:512 lid 1: gaf de doorverkoper het bericht, verzoek of de klacht onverwijld door? Het gaat om de doorverkoper bij wie de reiziger de reis afnam. -/
@[artikel "7:512" 1]
def art7_512_lid1_doorgegeven (doorHemVerkocht : Bool) (ontvangen doorgegeven : Option Reistijdstip) (onverwijld : Bool) : Bool := !doorHemVerkocht || ontvangen.all fun o => doorgegeven.any (o ≤ ·) && onverwijld

/-- Art. 7:512 lid 2: wanneer geldt het bericht als ontvangen door de organisator? Ontvangst door de doorverkoper is ontvangst door de organisator, dus het eerste moment telt. -/
@[artikel "7:512" 1, artikel "7:512" 2]
def art7_512_lid2_ontvangenOp (doorHemVerkocht : Bool) (bijOrganisator bijDoorverkoper : Option Reistijdstip) : Option Reistijdstip := eerste bijOrganisator (if doorHemVerkocht then bijDoorverkoper else none)

/-- **Klagen bij het reisbureau is klagen bij de organisator.** Komt de klacht op de laatste dag van de verjaringstermijn bij het reisbureau en een week later bij de organisator, dan is zij op tijd. Bij een willekeurig ander reisbureau niet. -/
theorem art7_512_lid1en2_reisbureau :
    let d := Datum.nr ⟨2028, 7, 14⟩; let opTijd (t : Option Reistijdstip) : Bool := (art7_511_lid7_laatsteDag (some (Datum.nr ⟨2026, 7, 14⟩)) (Datum.nr ⟨2026, 7, 14⟩)).any fun l => t.any fun t => decide (reisdag t ≤ l)
    let b := some (reistijdstip d 16); let o := some (reistijdstip (d + 7))
    opTijd (art7_512_lid2_ontvangenOp true o b) = true ∧ opTijd (art7_512_lid2_ontvangenOp false o b) = false ∧ art7_512_lid2_ontvangenOp true none b = b ∧ art7_512_lid2_ontvangenOp true b o = b ∧
    art7_510_lid2_gemeld (some 5) (art7_512_lid2_ontvangenOp true none (some 6)) true = true ∧
    art7_512_lid1_doorgegeven true b o true = true ∧ art7_512_lid1_doorgegeven true b none true = false ∧ art7_512_lid1_doorgegeven true b o false = false ∧ art7_512_lid1_doorgegeven true o b true = false ∧ art7_512_lid1_doorgegeven false b none false = true ∧
    art7_512_lid1_doorgegeven true none none false = true ∧ art7_512_lid1_doorgegeven true b b true = true := by decide +kernel

/-- Art. 7:512 lid 3: "de artikelen 510 tot en met 513a". -/
@[artikel "7:512" 3]
def art7_512_lid3_artikelen : List Reisartikel := [.a510, .a511, .a512, .a513, .a513a]

/-- Waar een vestiging ligt (art. 7:512 lid 3, 7:513a lid 6 en 7:513b lid 2). -/
@[artikel "7:512" 3, artikel "7:513a" 6, artikel "7:513b" 2]
inductive Vestigingsgebied where
  /-- Nederland, ook een "Europese lidstaat". -/
  | nederland
  /-- Een andere "Europese lidstaat". -/
  | andereLidstaat
  /-- De rest van de Europese Economische Ruimte. -/
  | overigeEER
  | daarbuiten
  deriving DecidableEq, Repr

/-- Art. 7:512 lid 3 met 7:500 onder j: is iemand met deze vestigingen "buiten de Europese Economische Ruimte" gevestigd (lezing 10)? -/
@[artikel "7:512" 3, artikel "7:500"]
def buitenEER (v : List (Vestigingsgebied × Reisvestiging)) : Bool := !v.any fun p => p.1 != .daarbuiten && p.2.telt

/-- Is iemand met deze vestigingen in Nederland gevestigd (art. 7:500 onder j en 7:513a lid 6)? -/
@[artikel "7:500", artikel "7:513a" 6]
def inNederlandGevestigd (v : List (Vestigingsgebied × Reisvestiging)) : Bool := v.any fun p => p.1 == .nederland && p.2.telt

/-- Is hij in een Europese lidstaat gevestigd (art. 7:500 onder j, 7:512 lid 3 en 7:513b lid 2)? -/
@[artikel "7:500", artikel "7:512" 3, artikel "7:513b" 2]
def inLidstaatGevestigd (v : List (Vestigingsgebied × Reisvestiging)) : Bool := v.any fun p => (p.1 == .nederland || p.1 == .andereLidstaat) && p.2.telt

/-- **Wie in Nederland is gevestigd, is in een lidstaat gevestigd, en wie dat is, zit in de Europese Economische Ruimte.** -/
theorem vestiging_nederland (v : List (Vestigingsgebied × Reisvestiging)) : (inNederlandGevestigd v = true → inLidstaatGevestigd v = true) ∧ (inLidstaatGevestigd v = true → buitenEER v = false) := by
  simp only [inNederlandGevestigd, inLidstaatGevestigd, buitenEER, List.any_eq_true, Bool.not_eq_false']
  refine ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, ?_⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, ?_⟩⟩ <;> revert h <;> cases p.1 <;> cases p.2.telt <;> decide

/-- Art. 7:512 lid 3: rust deze plicht van de organisator ook op de doorverkoper? Tenzij hij bewijst dat de organisator aan de artikelen voldoet. -/
@[artikel "7:512" 3]
def art7_512_lid3_opDoorverkoper (organisator doorverkoper : List (Vestigingsgebied × Reisvestiging)) (bewezen : List Reisartikel) (a : Reisartikel) : Bool :=
  buitenEER organisator && inLidstaatGevestigd doorverkoper && art7_512_lid3_artikelen.contains a && !art7_512_lid3_artikelen.all bewezen.contains

/-- **Verkoopt een Nederlands reisbureau een reis van een organisator in Dubai, dan staat het zelf voor de uitvoering en de garantie in.** Een postbus van de organisator in de EER verandert dat niet. De regels over overdracht, prijs en beëindiging (7:506 tot en met 7:509) gaan niet mee
over. Een doorverkoper in de EER maar buiten een lidstaat heeft deze plichten niet. -/
theorem art7_512_lid3_vanBuiten :
    let nl : List (Vestigingsgebied × Reisvestiging) := [(.nederland, {})]; let ver : List (Vestigingsgebied × Reisvestiging) := [(.daarbuiten, {})]
    Reisartikel.alle.filter (art7_512_lid3_opDoorverkoper ver nl []) = [.a510, .a511, .a512, .a513, .a513a] ∧ art7_512_lid3_opDoorverkoper nl nl [] .a510 = false ∧ art7_512_lid3_opDoorverkoper [(.overigeEER, {})] nl [] .a510 = false ∧
    art7_512_lid3_opDoorverkoper ((.andereLidstaat, { onbepaaldeTijd := false }) :: ver) nl [] .a510 = true ∧ art7_512_lid3_opDoorverkoper ((.andereLidstaat, {}) :: ver) nl [] .a510 = false ∧
    art7_512_lid3_opDoorverkoper ver [(.overigeEER, {})] [] .a510 = false ∧ art7_512_lid3_opDoorverkoper ver [(.nederland, { dienstenVandaaruit := false })] [] .a510 = false ∧ art7_512_lid3_opDoorverkoper ver [(.andereLidstaat, {})] [] .a510 = true ∧ art7_512_lid3_opDoorverkoper ver ver [] .a510 = false ∧
    art7_512_lid3_opDoorverkoper ver nl art7_512_lid3_artikelen .a510 = false ∧ art7_512_lid3_opDoorverkoper ver nl [.a510] .a510 = true ∧ art7_512_lid3_opDoorverkoper ver (nl ++ ver) [] .a510 = true := by decide

/-! ## Hulp en bijstand (art. 7:513) -/

/-- De hulp die art. 7:513 lid 1 noemt; "in het bijzonder", dus andere hulp kan ook nodig zijn. -/
@[artikel "7:513" 1]
inductive Reishulp where
  /-- a: goede informatie over medische diensten. -/ | medischeDiensten
  /-- a: en over plaatselijke autoriteiten. -/ | autoriteiten
  /-- a: en over consulaire bijstand. -/ | consulair
  /-- b: hulp bij communicatie op afstand. -/ | communicatie
  /-- b: hulp bij het vinden van alternatieve reisarrangementen. -/ | andereReis
  /-- Andere hulp. -/ | overig
  deriving DecidableEq, Repr

/-- Een reiziger in moeilijkheden (art. 7:513). Bedragen in centen. -/
@[artikel "7:513" 1, artikel "7:513" 2]
structure Reisnood where
  moeilijkheden : Bool := true
  /-- De terugkeer lukt niet door deze omstandigheid (art. 7:510 lid 9). -/
  gestrandDoor : Option Reisomstandigheid := none
  /-- De hulp die de reiziger nodig heeft (oordeel). -/
  nodig : List Reishulp := []
  gegeven : List Reishulp := []
  onverwijld : Bool := true
  /-- Lid 2: de moeilijkheden zijn het gevolg van opzet of nalatigheid van de reiziger. -/
  doorReiziger : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:513 lid 1: verkeert de reiziger in moeilijkheden? "daaronder begrepen de in artikel 510, lid 9, bedoelde omstandigheden". -/
@[artikel "7:513" 1]
def Reisnood.inNood (n : Reisnood) : Bool := n.moeilijkheden || n.gestrandDoor.any (·.onvermijdbaarEnBuitengewoon)

/-- Art. 7:513 lid 1: hielp de organisator onverwijld, met alles wat nodig was? -/
@[artikel "7:513" 1]
def Reisnood.geholpen (n : Reisnood) : Bool := !n.inNood || (n.onverwijld && n.nodig.all n.gegeven.contains)

/-- Art. 7:513 lid 2: welke vergoeding kan de organisator vragen? Alleen bij opzet of nalatigheid van de reiziger, een redelijk bedrag (`redelijk`, oordeel) en nooit meer dan zijn werkelijke kosten. -/
@[artikel "7:513" 2]
def Reisnood.vergoeding (n : Reisnood) (gevraagd redelijk werkelijk : Nat) : Nat := if n.doorReiziger then min gevraagd (min redelijk werkelijk) else 0

/-- **Ook wie door eigen schuld in de problemen komt, moet worden geholpen; alleen kan dat geld kosten.** Wie door overmacht niet naar huis kan, is altijd in nood. Ook hij betaalt niets, tenzij de moeilijkheden door zijn eigen opzet of nalatigheid komen. -/
theorem art7_513_hulp (g r w : Nat) :
    let n : Reisnood := { nodig := [.medischeDiensten, .communicatie], gegeven := [.communicatie, .medischeDiensten, .consulair] }
    n.geholpen = true ∧ ({ n with gegeven := [.communicatie] } : Reisnood).geholpen = false ∧ ({ n with onverwijld := false } : Reisnood).geholpen = false ∧ ({ n with doorReiziger := true, gegeven := [] } : Reisnood).geholpen = false ∧
    ({ n with moeilijkheden := false, gegeven := [] } : Reisnood).geholpen = true ∧ ({ n with moeilijkheden := false, gestrandDoor := some {}, gegeven := [] } : Reisnood).geholpen = false ∧
    ({ n with moeilijkheden := false, gestrandDoor := some { nietTeVermijden := false } } : Reisnood).inNood = false ∧ n.vergoeding g r w = 0 ∧ ({ n with doorReiziger := true } : Reisnood).vergoeding g r w ≤ w ∧
    ({ n with doorReiziger := true } : Reisnood).vergoeding 50 40 60 = 40 ∧ ({ n with doorReiziger := true } : Reisnood).vergoeding 50 60 45 = 45 ∧ ({ n with doorReiziger := true } : Reisnood).vergoeding 30 60 45 = 30 ∧
    ({ n with moeilijkheden := false, gestrandDoor := some {} } : Reisnood).vergoeding g r w = 0 ∧ ({ n with moeilijkheden := false, gestrandDoor := some {}, doorReiziger := true } : Reisnood).vergoeding 50 60 45 = 45 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_, by decide, by decide, by decide, rfl, by decide⟩
  simp only [Reisnood.vergoeding]; exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

/-- **Wat er volgens art. 7:504 in het contract staat, is ook wat de titel regelt.** In elk contract staat dat de organisator voor de uitvoering instaat (7:510 lid 1), bijstand biedt (7:513) en dat de reiziger gebreken meldt (7:510 lid 2). De organisator is dan verantwoordelijk voor elke
reisdienst van het pakket, en hulp die nodig is maar uitblijft, is een tekortkoming. -/
theorem art7_504_510_513_vermeld (c : Reiscontractfeiten) (d : Reisdienst) (hr : c.gegevens.reis.pakketOnderTitel = true) (hd : c.gegevens.reis.reisdiensten.contains d = true) (h : Reishulp) :
    c.nodig .aansprakelijkheid = true ∧ c.nodig .bijstand = true ∧ c.nodig .meldplicht = true ∧ art7_510_lid1_verantwoordelijk c.gegevens.reis d = true ∧ ({ nodig := [h] } : Reisnood).geholpen = false ∧ art7_510_lid2_gemeld (some 5) none true = false := by
  refine ⟨rfl, rfl, rfl, ?_, by cases h <;> decide, by decide⟩
  simp only [art7_510_lid1_verantwoordelijk, artikelGeldt_pakket _ true .a510 hr, hd]; rfl

/-! ## Financieel onvermogen van de organisator (art. 7:513a) -/

/-- Wat de maatregelen in ieder geval moeten dekken (art. 7:513a lid 2). -/
@[artikel "7:513a" 2]
inductive Insolventiepost where
  /-- a: redelijkerwijs voorzienbare kosten. -/ | voorzienbaar
  /-- b: wat door of namens reizigers is betaald, rekening houdend met de duur tussen aanbetaling, definitieve betaling en volledige uitvoering. -/ | betaald
  /-- c: de geraamde kosten voor repatriëring. -/ | repatriering
  deriving DecidableEq, Repr

/-- De maatregelen tegen financieel onvermogen (art. 7:513a lid 1 en 2 en 7:513b lid 1). -/
@[artikel "7:513a" 1, artikel "7:513a" 2, artikel "7:513b" 1]
structure Insolventiemaatregelen where
  /-- Een ander neemt de verplichtingen over. -/
  overneming : Bool := false
  /-- De reissom, of een evenredig deel, wordt terugbetaald. -/
  terugbetaling : Bool := true
  repatriering : Bool := true
  /-- De bedragen die gedekt moeten zijn, en die gedekt zijn. -/
  nodig : Insolventiepost → Nat := fun _ => 0
  gedekt : Insolventiepost → Nat := fun _ => 0

/-- Art. 7:513a lid 2: is elk van de drie posten gedekt? -/
@[artikel "7:513a" 2]
def Insolventiemaatregelen.dekt (m : Insolventiemaatregelen) : Bool := [Insolventiepost.voorzienbaar, .betaald, .repatriering].all fun p => decide (m.nodig p ≤ m.gedekt p)

/-- Art. 7:513a lid 1 en 2: zijn de maatregelen van de organisator goed? "hetzij" overneming "hetzij" terugbetaling, en repatriëring als de reis personenvervoer omvat. Is het geen pakketreis onder de titel, dan eist art. 7:513a lid 1 niets; voor een gekoppeld reisarrangement zie `Koppelaar.verzekerd`. -/
@[artikel "7:513a" 1, artikel "7:513a" 2]
def Insolventiemaatregelen.voldoet (m : Insolventiemaatregelen) (r : Reiscombinatie) : Bool := !r.pakketOnderTitel || ((m.overneming || m.terugbetaling) && (!r.heeft .vervoer || m.repatriering) && m.dekt)

/-- Art. 7:513a lid 1 en 7:513b lid 1: wat komt er terug als `genoten` van de `delen` al zijn genoten? Een evenredig deel van wat de organisator of de handelaar ontving (lezing 12), berekend als bij gedeeltelijke ontbinding (art. 6:270 en 6:271) van een ruil met dat bedrag als prijs. -/
@[artikel "7:513a" 1, artikel "7:513b" 1, artikel "6:270"]
def insolventieTerug (ontvangen delen genoten : Nat) : Nat := (({ prijs := ontvangen, betaald := ontvangen, delen := delen, geleverd := genoten } : Ruil).ongedaan (delen - genoten)).1

/-- **De organisator moet geregeld hebben dat iemand de reis overneemt of het geld teruggeeft, en dat de reiziger thuiskomt.** Bij een reis zonder vervoer hoeft dat laatste niet. Elk van de drie posten moet zijn gedekt. -/
theorem art7_513a_lid1en2_maatregelen :
    let m : Insolventiemaatregelen := { nodig := fun _ => 10, gedekt := fun _ => 10 }; let vlucht : Reiscombinatie := { voorbeeldReis with gronden := [.term true true] }
    m.voldoet vlucht = true ∧ ({ m with overneming := true, terugbetaling := false } : Insolventiemaatregelen).voldoet vlucht = true ∧ ({ m with terugbetaling := false } : Insolventiemaatregelen).voldoet vlucht = false ∧
    ({ m with repatriering := false } : Insolventiemaatregelen).voldoet vlucht = false ∧ ({ m with repatriering := false } : Insolventiemaatregelen).voldoet voorbeeldExcursie = true ∧
    (∀ p ∈ [Insolventiepost.voorzienbaar, .betaald, .repatriering], ({ m with gedekt := fun q => if q = p then 9 else 10 } : Insolventiemaatregelen).voldoet vlucht = false) := by decide

/-- **Van een aanbetaling komt hetzelfde deel terug als van de hele reissom.** Na vier van de tien dagen is dat zes tiende van het ontvangen bedrag: 300 euro van 500 euro, en niet het bedrag dat overblijft na aftrek van de volle prijs van vier dagen. Zonder genoten dagen komt
alles terug, na de hele reis niets. -/
theorem art7_513a_513b_evenredig (ontvangen : Nat) : insolventieTerug 50000 10 4 = 30000 ∧ insolventieTerug 100000 10 4 = 60000 ∧ insolventieTerug 20000 10 4 = 12000 ∧ insolventieTerug ontvangen 10 0 = ontvangen ∧ insolventieTerug 50000 10 10 = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  simp [insolventieTerug, Ruil.ongedaan, Ruil.prijsNa]

/-- Een reiziger van wie de organisator failliet gaat (art. 7:513a lid 1, 3 en 4). Landen zijn nummers. -/
@[artikel "7:513a" 1, artikel "7:513a" 3, artikel "7:513a" 4, artikel "7:513b" 1]
structure Insolventiegeval where
  /-- De pakketreis omvat personenvervoer; bij een gekoppeld reisarrangement: de handelaar is voor het vervoer verantwoordelijk (art. 7:513b lid 1). -/
  vervoer : Bool := true
  /-- De reiziger is al op de plaats van bestemming. -/
  opBestemming : Bool := true
  /-- Het onvermogen beïnvloedt de uitvoering van de reis. -/
  raaktUitvoering : Bool := true
  /-- Er is accommodatie nodig in afwachting van de repatriëring. -/
  kamerNodig : Bool := false
  /-- Lid 1: een ander neemt de verplichtingen over. Bij een gekoppeld reisarrangement kan dat niet in plaats van terugbetaling. -/
  overgenomen : Bool := false
  /-- Wat door of namens de reiziger is betaald. -/
  betaald : Nat := 0
  /-- Hoeveel delen, zoals dagen, de reisdiensten tellen, en hoeveel er zijn genoten. -/
  delen : Nat := 1
  genoten : Nat := 0
  woonland : Nat := 0
  vertrekland : Nat := 0
  /-- Waar de pakketreis is afgenomen. -/
  afnameland : Nat := 0
  /-- De lidstaat van de instantie die instaat voor de bescherming. -/
  instantieland : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:513a lid 3: kosteloze repatriëring (lezing 11). -/
@[artikel "7:513a" 3]
def Insolventiegeval.repatriering (g : Insolventiegeval) : Bool := g.vervoer && g.opBestemming && g.raaktUitvoering

/-- Art. 7:513a lid 3: en "indien nodig, de financiering van accommodatie". -/
@[artikel "7:513a" 3]
def Insolventiegeval.kamer (g : Insolventiegeval) : Bool := g.repatriering && g.kamerNodig

/-- Art. 7:513a lid 1: wat krijgt de reiziger terug? Niets als een ander de reis overneemt ("hetzij … hetzij"), anders het deel dat hij niet heeft genoten. -/
@[artikel "7:513a" 1]
def Insolventiegeval.terug (g : Insolventiegeval) : Nat := if g.overgenomen then 0 else insolventieTerug g.betaald g.delen g.genoten

/-- **Waar je woont, vertrekt of boekt, en waar het garantiefonds zit, maakt voor de bescherming niet uit.** Dat geldt voor de terugbetaling van lid 1 net zo goed als voor de reis naar huis en de kamer van lid 3. -/
theorem art7_513a_lid4_overal (g : Insolventiegeval) (a b c d : Nat) :
    let h : Insolventiegeval := { g with woonland := a, vertrekland := b, afnameland := c, instantieland := d }; h.terug = g.terug ∧ h.repatriering = g.repatriering ∧ h.kamer = g.kamer := ⟨rfl, rfl, rfl⟩

/-- **Gaat de organisator failliet terwijl je op je bestemming bent, dan kom je gratis thuis.** Ook het hotel tot de terugvlucht wordt betaald als dat nodig is, en je krijgt je geld terug voor wat je niet hebt genoten, tenzij een ander de reis overneemt. -/
theorem art7_513a_lid1en3_bescherming :
    ({} : Insolventiegeval).repatriering = true ∧ ({} : Insolventiegeval).kamer = false ∧ ({ kamerNodig := true } : Insolventiegeval).kamer = true ∧
    (∀ h ∈ [({ vervoer := false } : Insolventiegeval), { opBestemming := false }, { raaktUitvoering := false }], h.repatriering = false ∧ ({ h with kamerNodig := true } : Insolventiegeval).kamer = false) ∧
    ({ betaald := 50000, delen := 10, genoten := 4 } : Insolventiegeval).terug = 30000 ∧ ({ betaald := 50000, delen := 10, genoten := 4, overgenomen := true } : Insolventiegeval).terug = 0 := by decide

/-- Art. 7:513a lid 5: is voor niet-uitgevoerde reisdiensten op verzoek onverwijld terugbetaald? -/
@[artikel "7:513a" 5]
def art7_513a_lid5_voldaan (verzocht : Bool) (verschuldigd terugbetaald : Nat) (onverwijld : Bool) : Bool := !verzocht || verschuldigd == 0 || (decide (verschuldigd ≤ terugbetaald) && onverwijld)

/-- Art. 7:513a lid 6: gelden lid 1 tot en met 5 voor deze organisator? Is hij niet in Nederland gevestigd, dan als hij hier pakketreizen aanbiedt "of" zijn activiteiten op Nederland richt. -/
@[artikel "7:513a" 6]
def art7_513a_lid6_geldt (vestigingen : List (Vestigingsgebied × Reisvestiging)) (biedtHierAan richtOpNederland : Bool) : Bool := inNederlandGevestigd vestigingen || biedtHierAan || richtOpNederland

/-- **Ook een buitenlandse organisator die Nederlanders wil trekken, moet voor de garantie zorgen.** Terugbetalen moet meteen, als de reiziger erom vraagt. -/
theorem art7_513a_lid5en6 : art7_513a_lid6_geldt [(.nederland, {})] false false = true ∧ art7_513a_lid6_geldt [(.andereLidstaat, {})] true false = true ∧ art7_513a_lid6_geldt [(.daarbuiten, {})] false true = true ∧ art7_513a_lid6_geldt [(.andereLidstaat, {})] false false = false ∧
    art7_513a_lid6_geldt [(.nederland, { dienstenVandaaruit := false })] false false = false ∧ art7_513a_lid6_geldt [(.daarbuiten, {}), (.nederland, {})] false false = true ∧
    art7_513a_lid5_voldaan true 500 500 true = true ∧ art7_513a_lid5_voldaan true 500 499 true = false ∧ art7_513a_lid5_voldaan true 500 500 false = false ∧ art7_513a_lid5_voldaan false 500 0 false = true ∧ art7_513a_lid5_voldaan true 0 0 false = true := by decide

/-! ## Het gekoppelde reisarrangement (art. 7:513b) -/

/-- Wat de handelaar vooraf duidelijk maakt (art. 7:513b lid 2). -/
@[artikel "7:513b" 2]
inductive Koppelbericht where
  /-- a: de rechten die uitsluitend voor pakketreizen gelden, gelden niet. -/ | geenPakketrechten
  /-- a: elke dienstverlener is uitsluitend aansprakelijk voor zijn eigen diensten. -/ | ieder
  /-- b: er is bescherming bij insolventie volgens lid 1. -/ | insolventie
  deriving DecidableEq, Repr

/-- Hoe die informatie is gegeven (art. 7:513b lid 3). -/
@[artikel "7:513b" 3]
inductive Koppelformulier where
  /-- Met het standaardformulier uit bijlage II bij Richtlijn (EU) 2015/2302 dat bij dit soort arrangement hoort. -/
  | standaard
  /-- Zonder formulier, maar met de informatie die in de bijlage staat. -/
  | informatieUitBijlage
  | anders
  deriving DecidableEq, Repr

/-- Een handelaar die een gekoppeld reisarrangement faciliteert (art. 7:513b lid 1 tot en met 3). -/
@[artikel "7:513b" 1, artikel "7:513b" 2, artikel "7:513b" 3]
structure Koppelaar where
  maatregelen : Insolventiemaatregelen := {}
  /-- Hij is voor het personenvervoer verantwoordelijk. -/
  verantwoordelijkVervoer : Bool := false
  /-- Wanneer hij de reiziger inlichtte. -/
  ingelichtOp : Option Reistijdstip
  /-- Wanneer de reiziger is gebonden door een overeenkomst die tot het arrangement leidt, of door een daarmee overeenstemmend aanbod. -/
  gebonden : Reistijdstip
  vermeld : List Koppelbericht := [.geenPakketrechten, .ieder, .insolventie]
  wijze : Reisinfowijze := {}
  formulier : Koppelformulier := .standaard
  /-- Voor dit soort arrangement staat er een formulier in de bijlage. -/
  formulierBestaat : Bool := true
  /-- Waar hij is gevestigd. -/
  vestigingen : List (Vestigingsgebied × Reisvestiging) := [(.nederland, {})]
  /-- Hij is niet in Nederland gevestigd, maar biedt hier wel zulke arrangementen aan. -/
  biedtHierAan : Bool := false
  /-- Hij richt zijn activiteiten op Nederland. -/
  richtOpNederland : Bool := true

/-- Art. 7:513b lid 1, met 7:513a lid 2: zijn zijn maatregelen goed? Alleen terugbetaling, want overneming door een ander noemt dit lid niet; en repatriëring als hij voor het vervoer verantwoordelijk is. -/
@[artikel "7:513b" 1, artikel "7:513a" 2]
def Koppelaar.verzekerd (k : Koppelaar) : Bool := k.maatregelen.terugbetaling && (!k.verantwoordelijkVervoer || k.maatregelen.repatriering) && k.maatregelen.dekt

/-- **Zonder pakketreis eist art. 7:513a lid 1 geen garantie, maar wie boekingen koppelt, moet haar wel hebben.** Voor een losse vlucht met hotel, een dagtocht en een gekoppeld reisarrangement stelt 7:513a lid 1 geen eis. Voor de handelaar die een arrangement faciliteert, doet
art. 7:513b lid 1 dat: met dezelfde lege maatregelen is hij niet verzekerd. -/
theorem art7_513a_lid1_reikwijdte :
    let niets : Insolventiemaatregelen := { terugbetaling := false, repatriering := false, nodig := fun _ => 1 }
    (∀ r ∈ [voorbeeldReis, voorbeeldKoppeling, { voorbeeldExcursie with overnachting := false }], niets.voldoet r = true) ∧ niets.voldoet voorbeeldExcursie = false ∧
    ({ maatregelen := niets, ingelichtOp := some 5, gebonden := 6 } : Koppelaar).verzekerd = false ∧ ({ ingelichtOp := some 5, gebonden := 6 } : Koppelaar).verzekerd = true := by decide

/-- Art. 7:513b lid 2 en 3: is de reiziger ingelicht voordat hij is gebonden, volledig, opvallend en met het juiste formulier? -/
@[artikel "7:513b" 2, artikel "7:513b" 3]
def Koppelaar.ingelicht (k : Koppelaar) : Bool :=
  k.ingelichtOp.any (· < k.gebonden) && [Koppelbericht.geenPakketrechten, .ieder, .insolventie].all k.vermeld.contains && k.wijze.opvallend && k.formulier == (if k.formulierBestaat then .standaard else .informatieUitBijlage)

/-- Art. 7:513b lid 1 tot en met 3: leefde hij de voorschriften na? Voor lid 1 geldt art. 7:513a lid 6 overeenkomstig: een handelaar buiten Nederland valt eronder als hij hier aanbiedt of zich op Nederland richt. De plicht om in te lichten geldt "ook indien hij niet in een Europese lidstaat is gevestigd maar dergelijke activiteiten op Nederland richt". -/
@[artikel "7:513b" 1, artikel "7:513b" 2, artikel "7:513b" 3, artikel "7:513b" 4, artikel "7:513a" 6]
def Koppelaar.nageleefd (k : Koppelaar) : Bool := (!art7_513a_lid6_geldt k.vestigingen k.biedtHierAan k.richtOpNederland || k.verzekerd) && (!(inLidstaatGevestigd k.vestigingen || k.richtOpNederland) || k.ingelicht)

/-- **Wie losse boekingen koppelt, moet de reiziger vooraf zeggen dat het geen pakketreis is, en zijn geld verzekeren.** Een ander formulier dan het voorgeschreven is niet goed, tenzij de bijlage er geen heeft. Een overnemer regelen, zoals een organisator mag, is hier niet genoeg. -/
theorem art7_513b_lid1tot3_voorschriften :
    let k : Koppelaar := { ingelichtOp := some 5, gebonden := 6 }; let m : Insolventiemaatregelen := {}
    k.nageleefd = true ∧ ({ k with ingelichtOp := some 6 } : Koppelaar).nageleefd = false ∧ ({ k with ingelichtOp := none } : Koppelaar).nageleefd = false ∧
    (∀ b ∈ [Koppelbericht.geenPakketrechten, .ieder, .insolventie], ({ k with vermeld := k.vermeld.erase b } : Koppelaar).nageleefd = false) ∧ ({ k with wijze := { begrijpelijk := false } } : Koppelaar).nageleefd = false ∧
    ({ k with formulier := .informatieUitBijlage } : Koppelaar).nageleefd = false ∧ ({ k with formulier := .informatieUitBijlage, formulierBestaat := false } : Koppelaar).nageleefd = true ∧ ({ k with formulier := .anders, formulierBestaat := false } : Koppelaar).nageleefd = false ∧
    ({ k with maatregelen := { m with overneming := true, terugbetaling := false } } : Koppelaar).nageleefd = false ∧ ({ m with overneming := true, terugbetaling := false } : Insolventiemaatregelen).voldoet voorbeeldExcursie = true ∧
    ({ k with maatregelen := { m with repatriering := false } } : Koppelaar).nageleefd = true ∧ ({ k with maatregelen := { m with repatriering := false }, verantwoordelijkVervoer := true } : Koppelaar).nageleefd = false ∧
    ({ k with verantwoordelijkVervoer := true } : Koppelaar).nageleefd = true ∧ ({ k with maatregelen := { m with nodig := fun _ => 1 } } : Koppelaar).nageleefd = false ∧
    ({ k with verantwoordelijkVervoer := true, ingelichtOp := none } : Koppelaar).nageleefd = false := by decide

/-- **Waar de handelaar is gevestigd, bepaalt welke voorschriften hij moet naleven.** In Nederland beide. In een andere lidstaat moet hij altijd inlichten, maar zich hier alleen verzekeren als hij hier aanbiedt of zich op Nederland richt. Buiten de lidstaten hoeft hij ook alleen in te lichten
als hij zich op Nederland richt. Een postbus telt niet als vestiging. -/
theorem art7_513b_vestiging :
    let goed : Koppelaar := { ingelichtOp := some 5, gebonden := 6, richtOpNederland := false }; let stil : Koppelaar := { goed with ingelichtOp := none }; let onverzekerd : Koppelaar := { goed with maatregelen := { terugbetaling := false } }
    let op (g : Vestigingsgebied) (k : Koppelaar) : Koppelaar := { k with vestigingen := [(g, {})] }
    [Vestigingsgebied.nederland, .andereLidstaat, .overigeEER, .daarbuiten].map (fun g => ((op g stil).nageleefd, (op g onverzekerd).nageleefd)) = [(false, false), (false, true), (true, true), (true, true)] ∧
    (∀ g ∈ [Vestigingsgebied.nederland, .andereLidstaat, .overigeEER, .daarbuiten], ({ op g stil with richtOpNederland := true } : Koppelaar).nageleefd = false ∧ ({ op g onverzekerd with richtOpNederland := true } : Koppelaar).nageleefd = false ∧
      ({ op g onverzekerd with biedtHierAan := true } : Koppelaar).nageleefd = false ∧ (op g goed).nageleefd = true) ∧
    ({ stil with vestigingen := [(.nederland, { dienstenVandaaruit := false })] } : Koppelaar).nageleefd = true := by decide

/-- **Wie de regels voor losse koppelingen niet volgt, wordt behandeld als reisorganisator, maar niet helemaal.** Overdragen, beëindigen, uitvoering, schade en bijstand gelden dan, de informatieplichten en de regels over prijs en wijziging (7:507 en 7:508) niet. Voor een losse vlucht
en hotel geldt niets van de titel. -/
theorem art7_513b_lid4_gevolg :
    Reisartikel.alle.filter (voorbeeldKoppeling.artikelGeldt true) = [.a500, .a501, .a513a, .a513b, .a513c, .a513d] ∧
    Reisartikel.alle.filter (voorbeeldKoppeling.artikelGeldt false) = [.a500, .a501, .a506, .a509, .a510, .a511, .a512, .a513, .a513a, .a513b, .a513c, .a513d] ∧
    Reisartikel.alle.filter (voorbeeldExcursie.artikelGeldt true) = Reisartikel.alle.erase .a513b ∧ Reisartikel.alle.filter (voorbeeldReis.artikelGeldt false) = [] := by decide

/-- Art. 7:513b lid 4 met 7:500 onder m en 7:511 lid 2: de schadevergoeding als een dienst uit het gekoppelde arrangement niet of niet goed is uitgevoerd. -/
@[artikel "7:513b" 4, artikel "7:511" 2]
def Koppelaar.schadevergoeding (k : Koppelaar) (r : Reiscombinatie) (s : Reisschade) (reissom : Nat) (beding : Option Nat := none) : Nat :=
  if r.isGekoppeld then s.vergoeding r reissom beding k.nageleefd else 0

/-- Art. 7:513b lid 4 met 7:511 lid 1: de prijsverlaging bij een gekoppeld reisarrangement. -/
@[artikel "7:513b" 4, artikel "7:511" 1]
def Koppelaar.prijsverlaging (k : Koppelaar) (r : Reiscombinatie) (perioden : List Reisperiode) : Nat := if r.isGekoppeld then art7_511_lid1_verlaging r perioden k.nageleefd else 0

/-- **Vergeet de boekingssite de waarschuwing, dan draait zij op voor het slechte hotel van een ander.** Heeft zij alles goed gedaan, dan niet. -/
theorem art7_513b_lid4_schade :
    let k : Koppelaar := { ingelichtOp := some 5, gebonden := 6 }; let stil : Koppelaar := { k with ingelichtOp := none }; let hotel : Reisdienst := { inhoud := .accommodatie false false, verlener := 2, contract := 2 }
    let s : Reisschade := { dienst := hotel, bedrag := 500 }
    stil.schadevergoeding voorbeeldKoppeling s 1000 = 500 ∧ k.schadevergoeding voorbeeldKoppeling s 1000 = 0 ∧ stil.schadevergoeding voorbeeldKoppeling { s with uitvoering := .goed } 1000 = 0 ∧ stil.schadevergoeding voorbeeldReis s 1000 = 0 ∧
    stil.schadevergoeding voorbeeldKoppeling { s with dienst := voorbeeldHotel } 1000 = 0 ∧ stil.schadevergoeding voorbeeldExcursie { s with dienst := voorbeeldHotel } 1000 = 0 ∧
    stil.schadevergoeding { voorbeeldKoppeling with diensten := { inhoud := .overig } :: voorbeeldKoppeling.diensten } { s with dienst := { inhoud := .overig } } 1000 = 0 ∧
    stil.prijsverlaging voorbeeldKoppeling [{ dienst := hotel, passend := 80 }] = 80 ∧ k.prijsverlaging voorbeeldKoppeling [{ dienst := hotel, passend := 80 }] = 0 ∧ stil.prijsverlaging voorbeeldExcursie [{ dienst := voorbeeldHotel, passend := 80 }] = 0 := by decide

/-- Art. 7:513b lid 5: vertelde een andere handelaar, met wie de reiziger de overeenkomst sloot waaruit het arrangement ontstond, dat aan de handelaar die faciliteert? -/
@[artikel "7:513b" 5]
def art7_513b_lid5_gemeld (andereHandelaar gemeld : Bool) : Bool := !andereHandelaar || gemeld

/-- **Het hotel moet de boekingssite vertellen dat er is geboekt.** Sluit de site de overeenkomst zelf, dan is er niets te melden. -/
theorem art7_513b_lid5_melding (b : Bool) : art7_513b_lid5_gemeld true b = b ∧ art7_513b_lid5_gemeld false b = true := ⟨rfl, rfl⟩

/-! ## Boekingsfouten (art. 7:513c) -/

/-- Een fout bij het boeken (art. 7:513c onder a en b). -/
@[artikel "7:513c"]
inductive Boekingsfout where
  /-- a: door een technisch mankement in het boekingssysteem. `aanHem`: dat is aan de handelaar te wijten. -/
  | technisch (aanHem : Bool)
  /-- b: gemaakt tijdens het boekingsproces. `regelt`: de handelaar stemde ermee in de boeking te regelen; `pakketOfGekoppeld`: van een pakketreis of van reisdiensten uit een gekoppeld reisarrangement. -/
  | tijdensBoeken (regelt pakketOfGekoppeld : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:513c onder a en b: valt de fout onder het verbod? -/
@[artikel "7:513c"]
def Boekingsfout.telt : Boekingsfout → Bool
  | .technisch b => b
  | .tijdensBoeken b p => b && p

/-- Art. 7:513c: mag de handelaar zijn aansprakelijkheid voor deze fout uitsluiten of beperken? Alleen als zij aan de reiziger is te wijten, door onvermijdbare en buitengewone omstandigheden komt, of niet onder a of b valt. -/
@[artikel "7:513c"]
def Boekingsfout.magUitsluiten (f : Boekingsfout) (doorReiziger : Bool) (door : Option Reisomstandigheid := none) : Bool := doorReiziger || door.any (·.onvermijdbaarEnBuitengewoon) || !f.telt

/-- **Crasht de boekingssite, dan kan zij zich niet achter de kleine lettertjes verschuilen.** Tikt de reiziger zelf een verkeerde datum in, dan wel. -/
theorem art7_513c_boekingsfout :
    (∀ f ∈ [Boekingsfout.technisch true, .tijdensBoeken true true], f.magUitsluiten false = false ∧ f.magUitsluiten true = true ∧ f.magUitsluiten false (some {}) = true ∧ f.magUitsluiten false (some { nietTeVermijden := false }) = false) ∧
    (∀ f ∈ [Boekingsfout.technisch false, .tijdensBoeken false true, .tijdensBoeken true false], f.magUitsluiten false = true) := by decide

/-! ## Dwingend recht (art. 7:513d) -/

/-- Een beding in de overeenkomst (art. 7:513d lid 1). De eerste soort wijkt gewoon van een artikel af; de andere laat de titel zelf onder voorwaarden toe. -/
@[artikel "7:513d" 1]
inductive Reisbeding where
  /-- Een afwijking van een lid van een artikel; 0 als het artikel geen leden heeft. -/
  | afwijking (a : Reisartikel) (lid : Nat) (tenNadeleReiziger : Bool)
  /-- 7:507 lid 1: de prijs mag omhoog. -/
  | prijsverhoging (c : Prijsclausule)
  /-- 7:508 lid 1: de organisator mag eenzijdig wijzigen. `alleenOnbeduidend`: alleen bij onbeduidende wijzigingen. -/
  | wijziging (alleenOnbeduidend : Bool)
  /-- 7:509 lid 2. `wettelijk`: wat de reiziger bij deze beëindiging zonder het beding zou moeten betalen. -/
  | beeindigingsvergoeding (s : Standaardvergoeding) (wettelijk : Nat)
  /-- 7:511 lid 5 en 6: een beperking van de aansprakelijkheid voor deze schade. -/
  | aansprakelijkheid (s : Reisschade) (reissom maximum : Nat)
  /-- 7:513c. -/
  | boekingsfout (f : Boekingsfout) (doorReiziger : Bool) (door : Option Reisomstandigheid)
  deriving DecidableEq, Repr

/-- Over welk artikel en welk lid gaat het beding? -/
@[artikel "7:513d" 1]
def Reisbeding.bepaling : Reisbeding → Reisartikel × Nat
  | .afwijking a l _ => (a, l)
  | .prijsverhoging _ => (.a507, 1)
  | .wijziging _ => (.a508, 1)
  | .beeindigingsvergoeding .. => (.a509, 2)
  | .aansprakelijkheid .. => (.a511, 5)
  | .boekingsfout .. => (.a513c, 0)

/-- Laat de titel dit beding zelf toe, of is het niet in het nadeel van de reiziger? -/
@[artikel "7:513d" 1, artikel "7:507" 1, artikel "7:508" 1, artikel "7:509" 2, artikel "7:511" 6, artikel "7:513c"]
def Reisbeding.toegestaan : Reisbeding → Bool
  | .afwijking _ _ n => !n
  | .prijsverhoging c => c.voldoet
  | .wijziging b => b
  | .beeindigingsvergoeding s w => s.houdbaar w
  | .aansprakelijkheid s r m => s.magBeperken r m
  | .boekingsfout f b o => f.magUitsluiten b o

/-- Art. 7:513d lid 1: het gevolg van het beding bij reis `r`. Ten nadele van de reiziger mag niet van de titel worden afgeweken: zo'n beding is vernietigbaar (art. 3:40 lid 2). Een bepaling die voor deze reis niet geldt, staat er niet aan in de weg. -/
@[artikel "7:513d" 1, artikel "3:40" 2]
def Reisbeding.geldigheid (b : Reisbeding) (r : Reiscombinatie) (nageleefd : Bool := true) : Geldigheid := halfdwingend (r.lidGeldt nageleefd b.bepaling.1 b.bepaling.2) b.toegestaan

/-- **Bij een pakketreis is elk artikel dwingend ten gunste van de reiziger.** Alleen in zijn voordeel mag worden afgeweken. Bij een gekoppeld reisarrangement geldt dat voor de artikelen die daarop van toepassing zijn. -/
theorem art7_513d_lid1_heleTitel :
    Reisartikel.alle.filter (fun a => (Reisbeding.afwijking a 2 true).geldigheid voorbeeldExcursie == .vernietigbaar) = Reisartikel.alle.erase .a513b ∧ (∀ a ∈ Reisartikel.alle, (Reisbeding.afwijking a 2 false).geldigheid voorbeeldExcursie = .geldig) ∧
    Reisartikel.alle.filter (fun a => (Reisbeding.afwijking a 2 true).geldigheid voorbeeldKoppeling == .vernietigbaar) = [.a500, .a501, .a513a, .a513b, .a513c, .a513d] ∧
    (Reisbeding.afwijking .a509 1 true).geldigheid voorbeeldKoppeling false = .vernietigbaar ∧ (Reisbeding.afwijking .a509 1 true).geldigheid voorbeeldReis = .geldig := by decide

/-- **Ook bij een gekoppeld reisarrangement mag de bescherming bij insolventie niet worden uitgekleed.** Art. 7:513b lid 1 verklaart art. 7:513a lid 2 tot en met 6 van overeenkomstige toepassing, maar lid 1 niet: daarvoor heeft 7:513b een eigen regel. Bij een pakketreis geldt ook
lid 1. Dat hangt niet af van de naleving van de voorschriften. -/
theorem art7_513d_513a_gekoppeld (b : Bool) :
    (List.range 7).filter (fun l => (Reisbeding.afwijking .a513a l true).geldigheid voorbeeldKoppeling b == .vernietigbaar) = [0, 2, 3, 4, 5, 6] ∧ (Reisbeding.afwijking .a513a 1 true).geldigheid voorbeeldExcursie b = .vernietigbaar ∧
    (Reisbeding.afwijking .a513b 1 true).geldigheid voorbeeldKoppeling b = .vernietigbaar ∧ (Reisbeding.afwijking .a513a 3 false).geldigheid voorbeeldKoppeling b = .geldig ∧ (Reisbeding.afwijking .a513a 3 true).geldigheid voorbeeldReis b = .geldig := by cases b <;> decide

/-- **Vijf bedingen laat de titel zelf toe, en alleen binnen haar grenzen.** -/
theorem art7_513d_lid1_eigenRuimte :
    let g (b : Reisbeding) : Geldigheid := b.geldigheid voorbeeldExcursie; let s : Reisschade := { dienst := voorbeeldHotel, bedrag := 9000 }
    g (.prijsverhoging {}) = .geldig ∧ g (.prijsverhoging { vermeldtVerlaging := false }) = .vernietigbaar ∧ g (.wijziging true) = .geldig ∧ g (.wijziging false) = .vernietigbaar ∧
    g (.beeindigingsvergoeding { bedrag := 5 } 4) = .geldig ∧ g (.beeindigingsvergoeding { bedrag := 5, redelijk := false } 4) = .vernietigbaar ∧ g (.beeindigingsvergoeding { bedrag := 5, naarBesparing := false } 5) = .geldig ∧ g (.aansprakelijkheid s 1000 3000) = .geldig ∧ g (.aansprakelijkheid s 1000 2999) = .vernietigbaar ∧
    g (.boekingsfout (.technisch true) false none) = .vernietigbaar ∧ g (.boekingsfout (.technisch true) true none) = .geldig ∧
    [Reisbeding.prijsverhoging {}, .wijziging true, .beeindigingsvergoeding { bedrag := 5 } 4, .aansprakelijkheid s 1 1, .boekingsfout (.technisch true) true none].map (·.bepaling) = [(.a507, 1), (.a508, 1), (.a509, 2), (.a511, 5), (.a513c, 0)] := by decide

/-- Wat een organisator of handelaar over zijn rol verklaart (art. 7:513d lid 2). -/
@[artikel "7:513d" 2]
inductive Reisverklaring where
  | alleenDienstverlener
  | alleenTussenpersoon
  | andereHoedanigheid
  /-- Dat het geen pakketreis of gekoppeld reisarrangement is. -/
  | geenPakketOfKoppeling
  deriving DecidableEq, Repr

/-- Wie zich zo noemt, met wat hij verklaarde (art. 7:513d lid 2). -/
@[artikel "7:513d" 2]
structure Reisondernemer where
  rol : Reisaanbieder
  verklaring : Option Reisverklaring := none
  deriving DecidableEq, Repr

/-- Art. 7:513d lid 2: rusten de verplichtingen van de titel op hem als organisator of als handelaar die faciliteert? Wat hij werkelijk doet telt, niet wat hij verklaart. -/
@[artikel "7:513d" 2]
def Reisondernemer.gebonden (o : Reisondernemer) (r : Reiscombinatie) : Bool := r.titelGeldt && (o.rol.organisator r || o.rol.faciliteert r)

/-- **"Wij zijn slechts bemiddelaar" helpt niet.** Wie een pakketreis samenstelt en aanbiedt of een arrangement koppelt, blijft gebonden, wat hij ook verklaart. -/
theorem art7_513d_lid2_verklaring (o : Reisondernemer) (v : Option Reisverklaring) (r : Reiscombinatie) :
    ({ o with verklaring := v } : Reisondernemer).gebonden r = o.gebonden r ∧
    ({ rol := { steltSamen := true, biedtRechtstreeksAan := true }, verklaring := some .alleenTussenpersoon } : Reisondernemer).gebonden voorbeeldExcursie = true ∧
    ({ rol := { koppelt := true }, verklaring := some .geenPakketOfKoppeling } : Reisondernemer).gebonden voorbeeldKoppeling = true ∧ ({ rol := {} } : Reisondernemer).gebonden voorbeeldExcursie = false ∧
    ({ rol := { steltSamen := true, biedtRechtstreeksAan := true } } : Reisondernemer).gebonden { voorbeeldExcursie with overnachting := false } = false := ⟨rfl, by decide, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
