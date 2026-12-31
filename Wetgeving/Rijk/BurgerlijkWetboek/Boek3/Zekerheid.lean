import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 1: pand en hypotheek samen (art. 3:227–3:235)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Pand en hypotheek zijn hetzelfde soort recht op een ander soort goed: `zekerheidsrecht` (in `Verkrijging.lean`) kiest op grond van art. 3:10. Een art. 3:232 bestaat niet. Pand staat verder in `Pand.lean`, hypotheek in `Hypotheek.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Pand op een huis en hypotheek op een auto bestaan niet, maar hypotheek op een schip wel.** -/
theorem art3_227_huisAutoSchip : zekerheidsrecht voorbeeldGrond = .hypotheek ∧ zekerheidsrecht voorbeeldFiets = .pand ∧ zekerheidsrecht (.zaak {} true) = .hypotheek := by decide

/-- Beide zijn beperkte en afhankelijke rechten: met de vordering gaan zij over en teniet (art. 3:7 en 3:82). -/
theorem art3_227_afhankelijk (g : Goed) : art3_8_beperkt (zekerheidsrecht g) = true ∧ art3_82_gaatMee (zekerheidsrecht g) true = true := by
  unfold zekerheidsrecht; split <;> decide

/-- Art. 3:227 lid 2: het recht op een zaak omvat alles wat de eigendom omvat, dus ook de bestanddelen (art. 3:4 en 5:3). -/
@[artikel "3:227" 2]
def art3_227_omvat (v : Zaakverband) : Bool := art3_4_bestanddeel v

/-- Art. 3:228: alleen op goederen die overdraagbaar zijn. Een geldend beding dat alleen verpanding uitsluit, houdt het ook tegen (`Overdraagbaarheid.verpandbaar`, met de leeskeuze). Een beding dat aan executie niet in de weg staat, zoals het toestemmingsbeding bij erfpacht (art. 5:91 lid 1), houdt een hypotheek niet tegen: vul dan de overdraagbaarheid bij executie in, zie `art5_91_hypotheek`. -/
@[artikel "3:228"]
def art3_228_mogelijk (o : Overdraagbaarheid) (op : Dag) : Bool := o.verpandbaar op

/-- **Wie afspreekt dat zijn vordering niet mag worden overgedragen, kan haar ook niet verpanden**, als het geen handelsvordering is. Sluit de afspraak alleen verpanding uit, dan kan hij haar nog wel overdragen. -/
theorem art3_228_beding (d op : Dag) (h : d ≤ op) : let alleenPand : Overdraagbaarheid := .vordering false (some { gemaaktOp := d, strekking := .sluitVerpandingUit })
    art3_228_mogelijk (.vordering false (some { gemaaktOp := d })) op = false ∧ art3_228_mogelijk alleenPand op = false ∧ alleenPand.overdraagbaar op = true := by
  simp [art3_228_mogelijk, Overdraagbaarheid.verpandbaar, Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, Vorderingssoort.lid3Geldt, h]

/-- **Een ondernemer kan zijn openstaande facturen aan de bank verpanden, wat zijn klanten ook in hun inkoopvoorwaarden zetten** (sinds 1 oktober 2025 ook bij oude voorwaarden, art. 3:83 lid 3). -/
theorem art3_228_facturen (d op : Dag) (w : Verbodstrekking) (hd : d ≤ op) (ho : Datum.nr ⟨2025, 10, 1⟩ ≤ op) : art3_228_mogelijk (.vordering false (some { gemaaktOp := d, soort := .handel none, strekking := w })) op = true := by
  rw [art3_228_mogelijk, (art3_83_lid3_zonderGevolg false _ op rfl hd ho).2]; rfl

/-- **Wat art. 3:228 niet toelaat, kan men ook niet vestigen**: voor pand en hypotheek beslist bij `Overdracht` hetzelfde als hier, en niet of het goed kan worden overgedragen. Een particuliere vordering met een beding dat alleen verpanding uitsluit, kan men dus niet openbaar verpanden, wel overdragen en in vruchtgebruik geven. -/
theorem art3_228_vestiging (g : Goed) (x : Overdraagbaarheid) (op : Dag) (l : Levering) : Overdracht.overdraagbaar { goed := .beperktRecht (zekerheidsrecht g) g, handeling := .vestiging, levering := l, overdraagbaarheid := some (x, op) } = art3_228_mogelijk x op ∧
    (let o (h : Goederenhandeling) (g : Goed) : Overdracht := { goed := g, handeling := h, levering := .akteEnMededeling, overdraagbaarheid := some (.vordering false (some { gemaaktOp := 0, strekking := .sluitVerpandingUit }), 0) };
      (o .vestiging (.beperktRecht .pand (.vordering .opNaam))).geldig = false ∧ (o .overdracht (.vordering .opNaam)).geldig = true ∧ (o .vestiging (.beperktRecht .vruchtgebruik (.vordering .opNaam))).geldig = true) := by
  refine ⟨?_, by decide +kernel⟩
  cases h : g.registergoed <;> simp [Overdracht.overdraagbaar, Recht.vestigbaarOp, zekerheidsrecht, art3_8_beperkt, art3_228_mogelijk, h]

/-- Art. 3:229: het zekerheidsrecht geeft vanzelf pand op de vergoeding die in de plaats van het goed komt, boven elk ander pandrecht daarop. `anderPand`: wat andere pandhouders op die vergoeding te vorderen hebben. Uitkomst: wat de houder en de anderen van de uitkering krijgen. -/
@[artikel "3:229" 1, artikel "3:229" 2]
def art3_229_uitkering (uitkering vordering anderPand : Nat) : Nat × Nat := (min uitkering vordering, min (uitkering - vordering) anderPand)

/-- **Brandt het huis af, dan gaat de verzekeringsuitkering eerst naar de hypotheekbank**, ook als de eigenaar de polis eerder aan een ander verpandde. -/
theorem art3_229_brand (u v p : Nat) (h : u ≤ v) : art3_229_uitkering u v p = (u, 0) := by simp [art3_229_uitkering, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]

/-- Art. 3:230: het recht is ondeelbaar: zolang er iets openstaat, rust het op het hele goed. -/
@[artikel "3:230"]
def art3_230_rustOpGeheel (openstaand : List Nat) : Bool := decide (0 < openstaand.sum)

/-- **De erfgenaam die zijn helft van de schuld aflost, krijgt zijn helft van het huis niet vrij.** -/
theorem art3_230_helft (rest : Nat) (h : 0 < rest) : art3_230_rustOpGeheel [0, rest] = true := by simp [art3_230_rustOpGeheel, h]

/-- Voor welke vordering het recht is gevestigd (art. 3:231). -/
@[artikel "3:231" 1, artikel "3:231" 2]
structure GewaarborgdeVordering where
  toekomstig : Bool := false
  vorm : Vorderingsvorm := .opNaam
  opEenAnderDanDePandgever : Bool := false
  voldoendeBepaalbaar : Bool := true
  deriving DecidableEq, Repr

/-- Alleen bepaalbaarheid telt. -/
@[artikel "3:231" 1, artikel "3:231" 2]
def GewaarborgdeVordering.geldig (v : GewaarborgdeVordering) : Bool := v.voldoendeBepaalbaar

/-- Zekerheid voor andermans schuld of voor een lening die nog moet komen mag. -/
theorem art3_231_toekomstig (vorm : Vorderingsvorm) (a : Bool) : GewaarborgdeVordering.geldig { toekomstig := true, vorm := vorm, opEenAnderDanDePandgever := a } = true := rfl

/-- Art. 3:233 lid 1: een derde die zijn goed gaf, is aansprakelijk voor waardevermindering die de waarborg in gevaar brengt en hem te verwijten is. -/
@[artikel "3:233" 1]
def art3_233_aansprakelijk (waarborgInGevaar verwijtbaar : Bool) (waardevermindering : Nat) : Nat := if waarborgInGevaar && verwijtbaar then waardevermindering else 0

/-- Art. 3:233 lid 2: kosten anders dan onderhoud krijgt die derde terug als de schuldeiser zich op het goed verhaalde en voor zover het daardoor meer opbracht. -/
@[artikel "3:233" 2]
def art3_233_terug (verhaald : Bool) (kosten hogereOpbrengst : Nat) : Nat := if verhaald then min kosten hogereOpbrengst else 0

/-- Een goed dat voor dezelfde vordering is verbonden (art. 3:234). -/
@[artikel "3:234" 1, artikel "3:234" 2]
structure VerbondenGoed where
  naam : String
  /-- Van een derde die niet de schuldenaar is. -/
  vanDerde : Bool := false
  /-- Lid 2: er rust een beperkt recht op dat de schuldeiser niet hoeft te eerbiedigen. -/
  metWijkendBeperktRecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:234 lid 1 en 2: kan iemand verlangen dat andere goederen eerst worden verkocht? Bij weigering beslist de voorzieningenrechter; het verzoek schorst de executie en er is geen beroep (lid 3). -/
@[artikel "3:234" 1, artikel "3:234" 2, artikel "3:234" 3]
def VerbondenGoed.magEerstAnderVerlangen (g : VerbondenGoed) (andere : List VerbondenGoed) : Bool :=
  (g.vanDerde && andere.any (!·.vanDerde)) || (g.metWijkendBeperktRecht && !andere.isEmpty)

/-- **Ouders die hun huis verbonden voor de schuld van hun kind, kunnen eisen dat eerst het huis van het kind wordt verkocht.** Is er alleen hun huis, dan niet. -/
theorem art3_234_ouders : VerbondenGoed.magEerstAnderVerlangen { naam := "ouders", vanDerde := true } [{ naam := "kind" }] = true ∧ VerbondenGoed.magEerstAnderVerlangen { naam := "ouders", vanDerde := true } [] = false := by decide

/-- Art. 3:235: het beding dat de schuldeiser het goed zelf mag houden is nietig. Meebieden (art. 3:250 lid 3) en verblijf door de rechter (art. 3:251) kunnen wel. -/
@[artikel "3:235"]
def art3_235_toeeigeningsbeding : Geldigheid := .nietig

end Wetgeving.BurgerlijkWetboek
