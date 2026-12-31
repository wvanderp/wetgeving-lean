import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelenoverdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOprichting

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 2: aandelen in een bv (art. 2:190–2:194, 2:196–2:196c, 2:199, 2:201 en 2:202)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Aanbieden, vruchtgebruik, pand en uitkoop staan in `Boek2/BvOverdracht.lean`. Bedragen zijn hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat een aandeel is, en storten (art. 2:190–2:191b en 2:193) -/

/-- Art. 2:190: een recht zonder stem en zonder aanspraak op winst of reserves is geen aandeel. -/
@[artikel "2:190"]
def art2_190_aandeel (stemrecht winstOfReserves : Bool) : Bool := stemrecht || winstOfReserves

/-- Art. 2:191 lid 1: wat bij het nemen van een aandeel moet worden gestort: het nominale bedrag, min wat volgens afspraak later mag. -/
@[artikel "2:191" 1]
def art2_191_direct (nominaal bedongenUitstel : Nat) : Nat := nominaal - bedongenUitstel

/-- Wat er over later storten is bedongen (art. 2:191 lid 1, tweede zin). -/
@[artikel "2:191" 1]
inductive Stortingsuitstel where
  /-- "na verloop van een bepaalde tijd": vanaf deze dag moet het. -/
  | vanaf (dag : Dag)
  /-- "nadat de vennootschap het zal hebben opgevraagd": de dag waarop zij dat deed. -/
  | naOpvraag (opgevraagd : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 2:191 lid 1: het uitgestelde deel moet op deze dag worden gestort. Is de bv failliet of in vereffening, dan kunnen curator en vereffenaar eerder innen, wat er ook is bedongen (art. 2:193, `Opvrager.magInnen`). -/
@[artikel "2:191" 1]
def Stortingsuitstel.opeisbaar (u : Stortingsuitstel) (op : Dag) : Bool := match u with
  | .vanaf d => decide (d ≤ op)
  | .naOpvraag o => o.any (· ≤ op)

/-- **Uitstel zonder datum duurt tot de bv om het geld vraagt**, desnoods jaren. Vraagt zij niets, dan hoeft de aandeelhouder niets te doen, tenzij een curator of vereffenaar int (art. 2:193). -/
theorem art2_191_opvraag (d : Dag) : (Stortingsuitstel.naOpvraag none).opeisbaar d = false ∧ (Stortingsuitstel.naOpvraag (some d)).opeisbaar d = true ∧ (Stortingsuitstel.naOpvraag (some (d + 1))).opeisbaar d = false ∧
    (Stortingsuitstel.vanaf d).opeisbaar d = true ∧ (Stortingsuitstel.vanaf (d + 1)).opeisbaar d = false := by simp [Stortingsuitstel.opeisbaar]

-- Art. 2:191 lid 2 en 3 (geen ontheffing buiten de kapitaalvermindering, geen verrekening) luiden als art. 2:80 lid 3 en 4; art. 2:191b als art. 2:80b.
attribute [artikel "2:191" 2, artikel "2:191" 3] Stortingsverweer.slaagt
attribute [artikel "2:191b" 2] art2_80b_lid2_opTijd

/-- **Bij een bv kan de hele storting worden uitgesteld, bij een nv nooit meer dan drie vierde.** Verrekenen of kwijtschelden kan ook bij de bv niet. -/
theorem art2_191_uitstel (n : Nat) (t : Tegenvordering) : art2_191_direct (4 * n) (4 * n) = 0 ∧ n ≤ ({ nominaal := 4 * n, koers := 4 * n, bedongenUitstel := 4 * n } : Aandeelneming).direct ∧ art2_191_direct (4 * n) 0 = 4 * n ∧
    (Stortingsverweer.verrekening t).slaagt = false ∧ (Stortingsverweer.kwijtgescholden false).slaagt = false ∧ (Stortingsverweer.kwijtgescholden true).slaagt = true := by
  refine ⟨by simp [art2_191_direct], by simp [Aandeelneming.direct, Aandeelneming.onderPari]; omega, rfl, rfl, rfl, rfl⟩

/-- **Zonder stem en zonder winst blijft er niets over**: zo'n recht is geen aandeel. Een van beide is genoeg. -/
theorem art2_190_niets : art2_190_aandeel false false = false ∧ art2_190_aandeel true false = true ∧ art2_190_aandeel false true = true := by decide

/-- Art. 2:191a lid 2: storten "in een andere geldeenheid dan die waarin het nominale bedrag van de aandelen luidt" is toegestaan: bij de oprichting als de akte dat vermeldt, daarna met toestemming van de vennootschap, tenzij de statuten anders bepalen. -/
@[artikel "2:191a" 2]
def art2_191a_vreemdGeld (naOprichting inAkte toestemming : Bool) (statutenAnders : Option Bool) : Bool := if naOprichting then statutenAnders.getD toestemming else inAkte

/-- Waarmee een aandeel in een bv wordt volgestort. -/
@[artikel "2:191a" 1, artikel "2:191a" 2, artikel "2:191b" 1]
inductive StortingBv where
  /-- De munt van de storting en die van het nominale bedrag, als "EUR" of "USD"; de rest is als bij `Storting.vreemdGeld`. -/
  | geld (munt muntAandeel : String) (naOprichting inAkte toestemming : Bool)
  /-- Als bij `Storting.inNatura`. -/
  | inNatura (overeengekomen waardeerbaar : Bool)
  | werkOfDiensten
  deriving DecidableEq, Repr

/-- Art. 2:191a lid 1, 2 en 4 en 2:191b lid 1: deze storting kan. De maatstaf is de munt van het aandeel, dus op een dollaraandeel is de euro de andere munt. Bij een nv is dat altijd de euro of de
gulden (art. 2:67 en 2:80a). Bij een elektronische oprichting kan alleen inbreng in geld worden afgesproken. -/
@[artikel "2:191a" 1, artikel "2:191a" 2, artikel "2:191a" 4, artikel "2:191b" 1]
def art2_191a_toegestaan (s : StortingBv) (bijElektronischeOprichting : Bool) (statutenAnders : Option Bool := none) : Bool := match s with
  | .geld munt muntAandeel na akte toestemming => munt == muntAandeel || art2_191a_vreemdGeld na akte toestemming statutenAnders
  | .inNatura o w => (Storting.inNatura o w).toegestaan && !bijElektronischeOprichting
  | .werkOfDiensten => Storting.werkOfDiensten.toegestaan

/-- **Wie euro's stort op een dollaraandeel, heeft ook toestemming nodig; wie dollars stort niet.** Bij de oprichting moet het in de akte staan. De statuten van een bv kunnen het vrij laten of
verbieden; bij een nv blijft toestemming nodig. -/
theorem art2_191a_dollaraandeel (e b : Bool) : art2_191a_toegestaan (.geld "USD" "USD" b false false) e = true ∧ art2_191a_toegestaan (.geld "EUR" "EUR" b false false) e = true ∧
    art2_191a_toegestaan (.geld "EUR" "USD" true b false) e = false ∧ art2_191a_toegestaan (.geld "EUR" "USD" true b true) e = true ∧
    art2_191a_toegestaan (.geld "EUR" "USD" false false b) e = false ∧ art2_191a_toegestaan (.geld "USD" "EUR" false true b) e = true ∧
    art2_191a_toegestaan (.geld "USD" "EUR" true b false) e (some true) = true ∧ art2_191a_toegestaan (.geld "USD" "EUR" true b true) e (some false) = false ∧
    (Storting.vreemdGeld true b false).toegestaan = false := by cases e <;> cases b <;> decide

/-- Art. 2:191a lid 3: het bedrag waarvoor is voldaan, in centen van de munt van het aandeel: altijd naar de koers op de dag van de storting. `koers`: die centen voor honderd eenheden van de
gestorte munt. -/
@[artikel "2:191a" 3]
def art2_191a_voldaan (bedrag : Nat) (koers : Dag → Nat) (gestortOp : Dag) : Nat := bedrag * koers gestortOp / 100

/-- **Wie dollars stort in een bv, weet meteen waar hij aan toe is.** Bij een nv schuift de koers naar de dag van de oprichting als er te vroeg is gestort (art. 2:80a lid 3). -/
theorem art2_191a_dollars : let maart := Datum.nr ⟨2026, 3, 1⟩; let juni := Datum.nr ⟨2026, 6, 1⟩; let koers : Dag → Nat := fun d => if d < juni then 92 else 85
    art2_191a_voldaan 1000 koers maart = 920 ∧ ({ gestortOp := maart, oprichting := some juni, uiterlijk := juni } : VreemdeStorting).voldaan 1000 koers = 850 ∧
    art2_191a_vreemdGeld false true false none = true ∧ art2_191a_vreemdGeld false false true (some true) = false ∧ art2_191a_vreemdGeld true true false none = false ∧ art2_191a_vreemdGeld true false true none = true ∧ art2_191a_vreemdGeld true false false (some true) = true := by decide +kernel

/-- **Een bv die je vanaf je bank opricht, kan niet met je bestelbus worden volgestort.** Bij een gewone akte kan dat wel. Werk beloven telt nergens. -/
theorem art2_191a_bestelbus (e : Bool) (d : Dag) : art2_191a_toegestaan (.inNatura true true) true = false ∧ art2_191a_toegestaan (.inNatura true true) false = true ∧ art2_191a_toegestaan (.inNatura true false) false = false ∧ art2_191a_toegestaan (.inNatura false true) false = false ∧
    art2_191a_toegestaan (.geld "EUR" "EUR" false false false) true = true ∧ art2_191a_toegestaan .werkOfDiensten e = false ∧
    art2_80b_lid2_opTijd d none (d + 30) false = false ∧ art2_80b_lid2_opTijd d (some (d + 30)) (d + 30) false = true := by
  cases e <;> simp [art2_191a_toegestaan, art2_191a_vreemdGeld, Storting.toegestaan, art2_80b_lid2_opTijd]

-- Art. 2:193, eerste zin, en art. 2:84 geven vereffenaar en curator dezelfde bevoegdheid.
attribute [artikel "2:193"] Opvrager.magInnen

/-- Art. 2:193: wat de aandeelhouder in het faillissement betaalt. Was afgesproken dat hij later hoefde te storten, dan is de contante waarde op de dag van de faillietverklaring genoeg. -/
@[artikel "2:193"]
def art2_193_teBetalen (bedrag contanteWaarde : Nat) (stortenOp : Option Dag) (failliet : Dag) : Nat := if stortenOp.any (failliet < ·) then min bedrag contanteWaarde else bedrag

/-- **De curator kan alles meteen opvragen, maar wie pas over drie jaar hoefde te betalen, krijgt korting voor de rente.** Art. 2:84 geeft de aandeelhouder van een nv die korting niet. -/
theorem art2_193_korting (s : Bool) (d : Dag) : Opvrager.curator.magInnen s = true ∧ Opvrager.vereffenaar.magInnen s = true ∧ art2_193_teBetalen 100 90 (some (d + 1)) d = 90 ∧ art2_193_teBetalen 100 90 (some d) d = 100 ∧ art2_193_teBetalen 100 90 none d = 100 ∧
    art2_193_teBetalen 100 110 (some (d + 1)) d = 100 := by cases s <;> simp [Opvrager.magInnen, art2_193_teBetalen]

/-! ## Verplichtingen en eisen in de statuten (art. 2:192 en 2:192a) -/

/-- Wat de statuten van een bv aan het aandeelhouderschap kunnen verbinden (art. 2:192 lid 1). -/
@[artikel "2:192" 1]
inductive Aandeelhouderslast where
  /-- a: een verplichting tegenover de vennootschap, derden of elkaar, zoals leveren aan de coöperatie of geld lenen aan de bv. -/ | verbintenis
  /-- b: een eis, zoals een diploma. -/ | eis
  /-- c: in bepaalde gevallen zijn aandelen aanbieden en overdragen. -/ | aanbieden
  deriving DecidableEq, Repr

/-- Zo'n last en één aandeelhouder. -/
@[artikel "2:192" 1, artikel "2:192" 2]
structure Lastenregeling where
  last : Aandeelhouderslast
  /-- Lid 1: de last geldt voor alle aandelen, of voor de soort of aanduiding die hij heeft. -/
  geldtVoorZijnAandelen : Bool := true
  /-- De last is hem niet tegen zijn wil opgelegd. -/
  stemdeIn : Bool := true
  /-- De last wordt pas van kracht door een besluit van dit aangewezen orgaan; `Bool`: het is genomen. -/
  naBesluitVan : Option (Vennootschapsorgaan × Bool) := none
  /-- Dit door de statuten aangewezen orgaan gaf hem ontheffing. -/
  ontheffingDoor : Option Vennootschapsorgaan := none
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 1 en 2: hij is aan de last gebonden. -/
@[artikel "2:192" 1, artikel "2:192" 2]
def Lastenregeling.bindt (l : Lastenregeling) : Bool := l.geldtVoorZijnAandelen && l.stemdeIn && l.naBesluitVan.all (fun (o, genomen) => o.orgaan && genomen) && !l.ontheffingDoor.any (·.orgaan)

/-- **De statuten van een bv kunnen je verplichten de vennootschap geld te lenen, die van een nv niet.** Bij een nv is de storting de enige plicht die tegen iemands wil kan (art. 2:81). Wie niet instemde, zit er ook bij de bv niet aan vast. -/
theorem art2_192_lenen : Lastenregeling.bindt { last := .verbintenis } = true ∧ Lastenregeling.bindt { last := .verbintenis, stemdeIn := false } = false ∧ Lastenregeling.bindt { last := .verbintenis, geldtVoorZijnAandelen := false } = false ∧ art2_81_kanOpleggen .overig false = false ∧
    Lastenregeling.bindt { last := .eis, naBesluitVan := some (.bestuur, false) } = false ∧ Lastenregeling.bindt { last := .eis, naBesluitVan := some (.bestuur, true) } = true ∧ Lastenregeling.bindt { last := .eis, naBesluitVan := some (.buitenstaander, true) } = false ∧
    Lastenregeling.bindt { last := .aanbieden, ontheffingDoor := some .algemeneVergadering } = false ∧ Lastenregeling.bindt { last := .aanbieden, ontheffingDoor := some .buitenstaander } = true := by decide

/-- Welke prijs een aandeelhouder krijgt als hij aandelen moet aanbieden of verkopen. -/
@[artikel "2:192" 3, artikel "2:195" 1, artikel "2:195" 4]
inductive Prijsregeling where
  /-- De waarde volgens een of meer onafhankelijke deskundigen. -/
  | deskundigen
  /-- Een andere regel in de statuten, zoals de boekwaarde. `opgedrongen`: hem tegen zijn wil opgelegd. -/
  | afwijkend (opgedrongen : Bool) (prijs : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 3 en 2:195 lid 1 en 4: de prijs waarop deze aandeelhouder ten minste recht heeft. De waarde volgens deskundigen krijgt alleen "de aandeelhouder die dit verlangt". Een opgedrongen afwijkende regel bindt hem niet; dan geldt de
waarde volgens deskundigen. Het aanbod van 2:195 lid 1 kent alleen `deskundigen`. -/
@[artikel "2:192" 3, artikel "2:192a" 1, artikel "2:195" 1, artikel "2:195" 4]
def Prijsregeling.prijs (p : Prijsregeling) (waarde : Nat) (verlangt : Bool := true) : Nat :=
  let volgensWet := if verlangt then waarde else 0
  match p with
  | .deskundigen => volgensWet
  | .afwijkend opgedrongen b => if opgedrongen then volgensWet else b

/-- **Een "bad leaver" die instemde met de boekwaarde, krijgt de boekwaarde.** Wie nee zei, krijgt wat zijn aandelen waard zijn. Bij een nv is de waarde altijd het minimum (art. 2:87a lid 3): een regel met een andere prijs is daar ongeldig. -/
theorem art2_192_badLeaver (w b : Nat) : (Prijsregeling.afwijkend false b).prijs w = b ∧ (Prijsregeling.afwijkend true b).prijs w = w ∧ Prijsregeling.deskundigen.prijs w = w ∧ Blokkeringsregeling.toelaatbaar { deskundigenprijs := false } = false ∧
    Prijsregeling.deskundigen.prijs w false = 0 ∧ (Prijsregeling.afwijkend false b).prijs w false = b := ⟨rfl, rfl, rfl, by decide, rfl, rfl⟩

/-- De bv wijst kopers aan voor al zijn aandelen (art. 2:192 lid 4 en 2:192a lid 1). -/
@[artikel "2:192" 4, artikel "2:192a" 1]
structure Kopersaanwijzing where
  op : Dag
  regeling : Prijsregeling := .deskundigen
  verlangtWaarde : Bool := true
  /-- De waarde volgens onafhankelijke deskundigen, en wat de kopers bieden. -/
  waarde : Nat := 100
  geboden : Nat := 100
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 4, derde zin, en 2:192a lid 1, tweede zin: "Lid 3 is van overeenkomstige toepassing": kopers tellen alleen als hij de prijs van dat lid krijgt. -/
@[artikel "2:192" 4, artikel "2:192a" 1]
def Kopersaanwijzing.telt (k : Kopersaanwijzing) : Bool := decide (k.regeling.prijs k.waarde k.verlangtWaarde ≤ k.geboden)

/-- Drie maanden na het verzoek zijn er geen kopers aangewezen (art. 2:192 lid 4 en 2:192a lid 1). De termijn staat in de wet en is niet langer dan drie maanden, dus de Algemene termijnenwet verlengt haar als zij in een weekend of op een feestdag eindigt. -/
@[artikel "2:192" 4, artikel "2:192a" 1]
def drieMaandenZonderKoper (verzocht : Option Dag) (aangewezen : Option Kopersaanwijzing) (op : Dag) : Bool :=
  verzocht.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 3)).any (· < op) && !binnenTermijn d (.maanden 3) ((aangewezen.filter (·.telt)).map (·.op))

/-- Een recht dat de statuten kunnen opschorten (art. 2:192 lid 4). -/
@[artikel "2:192" 4]
inductive Aandeelrecht where
  | stemrecht | uitkeringen | vergaderrecht
  deriving DecidableEq, Repr

/-- Een aandeelhouder van een bv die een last niet nakomt of niet aan een eis voldoet. -/
@[artikel "2:192" 4, artikel "2:192" 5]
structure SchorsingBv where
  last : Lastenregeling
  nietNagekomen : Bool := true
  /-- De rechten die de statuten dan opschorten. -/
  schortOp : List Aandeelrecht := [.stemrecht, .uitkeringen, .vergaderrecht]
  /-- Naast de geschonden last: een plicht om zijn aandelen aan te bieden, bijvoorbeeld omdat hij niet meer aan een eis voldoet. -/
  aanbiedplicht : Option Lastenregeling := none
  /-- Die plicht is nagekomen. -/
  aanbiedplichtNagekomen : Bool := false
  /-- De dag waarop hij vroeg om kopers voor al zijn aandelen, en de aanwijzing door de bv. -/
  verzocht : Option Dag := none
  aangewezen : Option Kopersaanwijzing := none
  /-- Zonder hem kan nog ten minste één ander stemmen. -/
  anderKanStemmen : Bool := true
  /-- Lid 5: de dag waarop bleek dat er voor de aangeboden aandelen geen kopers zijn. -/
  geenGegadigdenOp : Option Dag := none
  /-- De statuten geven de bv een onherroepelijke volmacht als hij niet binnen een redelijke termijn aanbiedt, en die is voorbij. -/
  volmachtNaTermijn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 4 en 5: hij is volgens de statuten gehouden zijn aandelen aan te bieden en over te dragen, of hij dat nu al deed of niet. -/
@[artikel "2:192" 4, artikel "2:192" 5]
def SchorsingBv.moetAanbieden (s : SchorsingBv) : Bool := (s.last.last == .aanbieden && s.last.bindt) || s.aanbiedplicht.any fun a => a.last == .aanbieden && a.bindt

/-- Art. 2:192 lid 5: hij komt die plicht niet na. -/
@[artikel "2:192" 5]
def SchorsingBv.biedtNietAan (s : SchorsingBv) : Bool := (s.last.last == .aanbieden && s.last.bindt && s.nietNagekomen) || (!s.aanbiedplichtNagekomen && s.aanbiedplicht.any fun a => a.last == .aanbieden && a.bindt)

/-- Art. 2:192 lid 5: hij is onherroepelijk ontheven van zijn plicht om aan te bieden, en van de opschorting: er is niemand die de aandelen kan overnemen. Komt er later toch een koper, dan leeft de plicht niet op. -/
@[artikel "2:192" 5]
def SchorsingBv.ontheven (s : SchorsingBv) (op : Dag) : Bool := s.moetAanbieden && s.geenGegadigdenOp.any (· ≤ op)

/-- Art. 2:192 lid 4 en 5: dit recht is op deze dag opgeschort. Dat vervalt als door de opschorting van het stemrecht niemand meer zou kunnen stemmen, als hij is ontheven, en, als hij niet hoeft aan te bieden, na drie maanden zonder koper. -/
@[artikel "2:192" 4, artikel "2:192" 5]
def SchorsingBv.opgeschort (s : SchorsingBv) (recht : Aandeelrecht) (op : Dag) : Bool :=
  s.schortOp.contains recht && s.last.bindt && s.nietNagekomen && (s.anderKanStemmen || !s.schortOp.contains .stemrecht) && !s.ontheven op &&
    (s.moetAanbieden || !drieMaandenZonderKoper s.verzocht s.aangewezen op)

/-- Art. 2:192 lid 5: de bv kan de aandelen namens hem aanbieden en leveren, ook als hij failliet is of in de schuldsanering zit (`_failliet`). Zonder kopers ontbreekt de volmacht. -/
@[artikel "2:192" 5]
def SchorsingBv.bvGevolmachtigd (s : SchorsingBv) (_failliet : Bool) (op : Dag) : Bool := s.biedtNietAan && s.volmachtNaTermijn && !s.ontheven op

vereist Faillissementswet voor SchorsingBv.bvGevolmachtigd omdat "art. 2:192 lid 5: de schuldsaneringsregeling natuurlijke personen"

/-- **Een aandeelhouder kan op slot worden gezet, maar niet voor altijd en niet allemaal tegelijk.** Zijn alle aandeelhouders in gebreke, dan kan toch iemand stemmen. Bij een nv ontbreekt die laatste regel. -/
theorem art2_192_opSlot : let d := Datum.nr ⟨2026, 9, 1⟩; let s : SchorsingBv := { last := { last := .eis } }
    s.opgeschort .stemrecht d = true ∧ ({ s with verzocht := some d } : SchorsingBv).opgeschort .stemrecht (Datum.nr ⟨2026, 12, 1⟩) = true ∧ ({ s with verzocht := some d } : SchorsingBv).opgeschort .stemrecht (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ s with verzocht := some d, aangewezen := some { op := Datum.nr ⟨2026, 12, 1⟩ } } : SchorsingBv).opgeschort .stemrecht (Datum.nr ⟨2026, 12, 2⟩) = true ∧ ({ s with verzocht := some d, aangewezen := some { op := Datum.nr ⟨2026, 12, 2⟩ } } : SchorsingBv).opgeschort .stemrecht (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ s with anderKanStemmen := false } : SchorsingBv).opgeschort .stemrecht d = false ∧ ({ s with nietNagekomen := false } : SchorsingBv).opgeschort .stemrecht d = false ∧ ({ s with schortOp := [] } : SchorsingBv).opgeschort .stemrecht d = false ∧
    ({ s with last := { last := .eis, stemdeIn := false } } : SchorsingBv).opgeschort .stemrecht d = false ∧ ({ s with geenGegadigdenOp := some d } : SchorsingBv).opgeschort .stemrecht d = true := by decide +kernel

/-- **Valt het einde van de drie maanden op Eerste Kerstdag, dan heeft de bv tot maandag 28 december om kopers aan te wijzen.** Pas daarna leven de rechten op. -/
theorem art2_192_kerst : let v := Datum.nr ⟨2026, 9, 25⟩; let maandag := Datum.nr ⟨2026, 12, 28⟩
    drieMaandenZonderKoper (some v) none maandag = false ∧ drieMaandenZonderKoper (some v) none (maandag + 1) = true ∧ drieMaandenZonderKoper (some v) (some { op := maandag }) (maandag + 1) = false ∧
    drieMaandenZonderKoper (some v) (some { op := maandag + 1 }) (maandag + 1) = true ∧ drieMaandenZonderKoper (some v) (some { op := v - 1 }) (maandag + 1) = true := by decide +kernel

/-- **Kopers die te weinig bieden, tellen niet.** Wie de waarde wil en niet instemde met de boekwaarde, wordt niet met de boekwaarde afgescheept. Wie er wel mee instemde of niet om de waarde vraagt, wel. -/
theorem art2_192_teLaagBod (d : Dag) : let k : Kopersaanwijzing := { op := d, regeling := .afwijkend true 40, geboden := 40 }
    k.telt = false ∧ ({ k with geboden := 100 } : Kopersaanwijzing).telt = true ∧ ({ k with regeling := .afwijkend false 40 } : Kopersaanwijzing).telt = true ∧ ({ k with regeling := .deskundigen } : Kopersaanwijzing).telt = false ∧
    ({ k with verlangtWaarde := false } : Kopersaanwijzing).telt = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Kopersaanwijzing.telt, Prijsregeling.prijs]

/-- Een aanwijzing onder de prijs van lid 3 houdt de aandeelhouder dus niet langer op slot. -/
theorem art2_192_teLaagBod_opSlot : let d := Datum.nr ⟨2026, 9, 1⟩; let s : SchorsingBv := { last := { last := .eis }, verzocht := some d, aangewezen := some { op := d, regeling := .afwijkend true 40, geboden := 40 } }
    s.opgeschort .stemrecht (Datum.nr ⟨2026, 12, 2⟩) = false ∧ ({ s with aangewezen := some { op := d } } : SchorsingBv).opgeschort .stemrecht (Datum.nr ⟨2026, 12, 2⟩) = true := by decide +kernel

/-- **Worden alleen de uitkeringen opgeschort, dan mag dat ook bij de enige aandeelhouder**: hij kan gewoon stemmen. Rechten die de statuten niet noemen, houdt hij. -/
theorem art2_192_alleenDividend : let s : SchorsingBv := { last := { last := .eis }, schortOp := [.uitkeringen], anderKanStemmen := false }
    s.opgeschort .uitkeringen 0 = true ∧ s.opgeschort .stemrecht 0 = false ∧ s.opgeschort .vergaderrecht 0 = false ∧ ({ s with schortOp := [.uitkeringen, .stemrecht] } : SchorsingBv).opgeschort .uitkeringen 0 = false := by decide

/-- **Moet je je aandelen aanbieden en treuzel je, dan verkoopt de bv ze voor je**, ook als je failliet bent. Wil niemand ze hebben, dan ben je voorgoed van de plicht af, ook als er later toch een koper komt en ook als je netjes had aangeboden. -/
theorem art2_192_treuzelen (f : Bool) (d later : Dag) (h : d ≤ later) : let s : SchorsingBv := { last := { last := .aanbieden }, volmachtNaTermijn := true }
    s.bvGevolmachtigd f d = true ∧ ({ s with volmachtNaTermijn := false } : SchorsingBv).bvGevolmachtigd f d = false ∧ ({ s with geenGegadigdenOp := some d } : SchorsingBv).bvGevolmachtigd f later = false ∧ ({ s with geenGegadigdenOp := some d } : SchorsingBv).ontheven later = true ∧
    ({ s with geenGegadigdenOp := some d } : SchorsingBv).opgeschort .stemrecht later = false ∧ ({ s with geenGegadigdenOp := some (d + 1) } : SchorsingBv).ontheven d = false ∧ s.ontheven d = false ∧
    ({ s with verzocht := some 0 } : SchorsingBv).opgeschort .stemrecht 5000 = true ∧ ({ s with nietNagekomen := false } : SchorsingBv).bvGevolmachtigd f d = false ∧ ({ s with last := { last := .eis } } : SchorsingBv).bvGevolmachtigd f d = false ∧
    ({ s with last := { last := .aanbieden, stemdeIn := false }, geenGegadigdenOp := some d } : SchorsingBv).ontheven d = false ∧ ({ s with last := { last := .aanbieden, stemdeIn := false } } : SchorsingBv).bvGevolmachtigd f d = false ∧
    ({ s with nietNagekomen := false, geenGegadigdenOp := some d } : SchorsingBv).ontheven later = true := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rfl, by decide +kernel, rfl, rfl, rfl, rfl, ?_⟩ <;>
    simp [SchorsingBv.bvGevolmachtigd, SchorsingBv.opgeschort, SchorsingBv.ontheven, SchorsingBv.moetAanbieden, Lastenregeling.bindt, h]

/-- **Wie zijn diploma kwijt is en daarom zijn aandelen moet aanbieden, komt er niet na drie maanden vanaf.** Zonder die aanbiedplicht wel. -/
theorem art2_192_eisEnAanbieden : let d := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2026, 12, 2⟩
    let s : SchorsingBv := { last := { last := .eis }, aanbiedplicht := some { last := .aanbieden }, verzocht := some d }
    s.opgeschort .stemrecht later = true ∧ ({ s with aanbiedplicht := none } : SchorsingBv).opgeschort .stemrecht later = false ∧ ({ s with aanbiedplicht := some { last := .aanbieden, stemdeIn := false } } : SchorsingBv).opgeschort .stemrecht later = false ∧
    ({ s with aanbiedplicht := some { last := .verbintenis } } : SchorsingBv).opgeschort .stemrecht later = false ∧ ({ s with volmachtNaTermijn := true } : SchorsingBv).bvGevolmachtigd false later = true ∧ ({ s with volmachtNaTermijn := true, aanbiedplichtNagekomen := true } : SchorsingBv).bvGevolmachtigd false later = false ∧
    ({ s with volmachtNaTermijn := true, aanbiedplicht := some { last := .aanbieden, stemdeIn := false } } : SchorsingBv).biedtNietAan = false ∧ ({ s with volmachtNaTermijn := true, aanbiedplicht := some { last := .verbintenis } } : SchorsingBv).biedtNietAan = false ∧
    ({ s with geenGegadigdenOp := some d } : SchorsingBv).opgeschort .stemrecht later = false := by decide +kernel

/-- Art. 2:192a: een aandeelhouder die niet aan een last (lid 1) of prijsregel (lid 2) is gebonden, kan zijn aandelen op deze dag aan een ander overdragen die er dan ook niet aan is gebonden: overdracht was anders (vrijwel) onmogelijk, drie maanden na zijn verzoek
was er geen koper tegen de prijs van art. 2:192 lid 3, en het is binnen zes maanden daarna. De zes maanden lopen vanaf de einddag die de Algemene termijnenwet aanwijst; zelf worden zij niet verlengd, want zij zijn langer dan drie maanden. -/
@[artikel "2:192a" 1, artikel "2:192a" 2]
def art2_192a_vrij (zelfGebonden uiterstBezwaarlijk : Bool) (verzocht : Option Dag) (aangewezen : Option Kopersaanwijzing) (op : Dag) : Bool :=
  !zelfGebonden && uiterstBezwaarlijk && drieMaandenZonderKoper verzocht aangewezen op && verzocht.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 3)).any fun e => decide (op ≤ Kalender.maandenLater e 6)

/-- **Wie nee zei tegen een nieuwe verplichting, moet zijn aandelen nog wel kunnen verkopen.** Vindt de bv in drie maanden geen koper, dan heeft hij een half jaar om ze zonder die last aan een ander over te doen. -/
theorem art2_192a_halfJaar : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_192a_vrij false true (some d) none (Datum.nr ⟨2026, 12, 1⟩) = false ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2026, 12, 2⟩) = true ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2027, 6, 1⟩) = true ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2027, 6, 2⟩) = false ∧
    art2_192a_vrij true true (some d) none (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false false (some d) none (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false true (some d) (some { op := d }) (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false true none none d = false ∧
    art2_192a_vrij false true (some d) (some { op := d, geboden := 99 }) (Datum.nr ⟨2026, 12, 2⟩) = true := by decide +kernel

/-- **Een verzoek van 25 september geeft vrijheid van 29 december tot en met 28 juni**, omdat de drie maanden pas op maandag 28 december eindigen. -/
theorem art2_192a_kerst : let v := some (Datum.nr ⟨2026, 9, 25⟩)
    art2_192a_vrij false true v none (Datum.nr ⟨2026, 12, 28⟩) = false ∧ art2_192a_vrij false true v none (Datum.nr ⟨2026, 12, 29⟩) = true ∧
    art2_192a_vrij false true v none (Datum.nr ⟨2027, 6, 28⟩) = true ∧ art2_192a_vrij false true v none (Datum.nr ⟨2027, 6, 29⟩) = false := by decide +kernel

/-! ## Het register (art. 2:194) -/

/-- Wat er van een houder van een certificaat met vergaderrecht in het register staat (art. 2:194 lid 1, laatste zin). -/
@[artikel "2:194" 1]
structure Certificaathoudervermelding where
  naamEnAdres : Bool := true
  /-- De datum waarop het vergaderrecht aan zijn certificaat is verbonden. -/
  datumVergaderrecht : Bool := true
  datumErkenningOfBetekening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:194 lid 1, laatste zin: de vermelding is volledig. -/
@[artikel "2:194" 1]
def Certificaathoudervermelding.volledig (c : Certificaathoudervermelding) : Bool := c.naamEnAdres && c.datumVergaderrecht && c.datumErkenningOfBetekening

/-- Een inschrijving in het aandeelhoudersregister van een bv. -/
@[artikel "2:194" 1, artikel "2:194" 2]
structure RegisterregelBv where
  /-- Wat ook in het register van een nv staat (art. 2:85). -/
  basis : Registerregel := {}
  /-- De soort of aanduiding van de aandelen. -/
  soort : Bool := true
  /-- Hij is niet gebonden aan een last van art. 2:192 lid 1; `some b`: dat is wel of niet vermeld. -/
  nietGebondenVermeld : Option Bool := none
  /-- Voor elke certificaathouder met vergaderrecht wat er is vermeld; `none`: hij staat er niet in. -/
  certificaathouders : List (Option Certificaathoudervermelding) := []
  deriving DecidableEq, Repr

/-- Art. 2:194 lid 1 en 2: het register is op dit punt volledig. -/
@[artikel "2:194" 1, artikel "2:194" 2]
def RegisterregelBv.volledig (r : RegisterregelBv) : Bool := r.basis.volledig && r.soort && r.nietGebondenVermeld.getD true && r.certificaathouders.all (·.any (·.volledig))

/-- Art. 2:194 lid 1–3: wie tekortschoot: (het bestuur, de aandeelhouder, een pandhouder, vruchtgebruiker of certificaathouder). "Aandeelhouders en anderen" geven het bestuur tijdig hun eigen "gegevens ingevolge lid 1"; deed iemand dat niet, dan kan het
bestuur niet worden verweten dat die gegevens ontbreken. Wat het bestuur zelf weet, zoals het gestorte bedrag en een verleend ontslag (lid 2), blijft zijn taak. -/
@[artikel "2:194" 1, artikel "2:194" 2, artikel "2:194" 3]
def art2_194_lid3_tekort (houderOpTijd anderenOpTijd : Bool) (r : RegisterregelBv) : Bool × Bool × Bool :=
  let r1 : RegisterregelBv := if houderOpTijd then r else { r with basis := { r.basis with naamEnAdres := true, datumVerkrijging := true } }
  let r2 : RegisterregelBv := if anderenOpTijd then r1 else { r1 with basis := { r1.basis with beperkteRechten := [] }, certificaathouders := [] }
  (!r2.volledig, !houderOpTijd, !anderenOpTijd)

/-- **Vergeet het bestuur een ontslag of het gestorte bedrag aan te tekenen, dan kan het zich niet achter een trage aandeelhouder verschuilen.** Ontbreekt diens eigen adres, dan wel. Voor een certificaathouder geldt hetzelfde. -/
theorem art2_194_ontslagVergeten : let r : RegisterregelBv := { basis := { ontslagAangetekend := some false } }; let adres : RegisterregelBv := { basis := { naamEnAdres := false } }; let cert : RegisterregelBv := { certificaathouders := [some { naamEnAdres := false }] }
    art2_194_lid3_tekort false true r = (true, true, false) ∧ art2_194_lid3_tekort true true r = (true, false, false) ∧ art2_194_lid3_tekort false true adres = (false, true, false) ∧ art2_194_lid3_tekort true true adres = (true, false, false) ∧
    art2_194_lid3_tekort false true { basis := { datumVerkrijging := false } } = (false, true, false) ∧ art2_194_lid3_tekort false false { basis := { naamEnAdres := false, gestortBedrag := false } } = (true, true, true) ∧ art2_194_lid3_tekort false false { nietGebondenVermeld := some false } = (true, true, true) ∧
    art2_194_lid3_tekort true false cert = (false, false, true) ∧ art2_194_lid3_tekort true true cert = (true, false, false) ∧ art2_194_lid3_tekort false true cert = (true, true, false) ∧ art2_194_lid3_tekort true false { basis := { beperkteRechten := [none] } } = (false, false, true) ∧
    art2_194_lid3_tekort true false adres = (true, false, true) ∧ art2_194_lid3_tekort true true {} = (false, false, false) := by decide

-- Art. 2:194 lid 4: het uittreksel is "om niet", en rust er een vruchtgebruik of pandrecht op het aandeel, dan staat erin wie de rechten van art. 2:197, 2:198 en 2:227 heeft; zoals bij de nv.
attribute [artikel "2:194" 4] art2_85_lid3_uittrekselGoed
-- Art. 2:194 lid 5, laatste zin: een afschrift van de openbare gegevens kost "ten hoogste" de kostprijs.
attribute [artikel "2:194" 5] hooguitKostprijs

/-- **Voor het uittreksel over je eigen aandelen betaal je niets; wie wil weten welke aandelen niet zijn volgestort, betaalt hooguit de kosten.** Een verpand aandeel vraagt ook de naam van wie stemt en vergadert. -/
theorem art2_194_gratis : art2_85_lid3_uittrekselGoed 0 false false = true ∧ art2_85_lid3_uittrekselGoed 1 false false = false ∧ art2_85_lid3_uittrekselGoed 0 true false = false ∧ art2_85_lid3_uittrekselGoed 0 true true = true ∧
    hooguitKostprijs 25 4 = 4 := by decide

/-- Wie het register van een bv wil zien. `metVergaderrecht`: hij heeft het recht van art. 2:227. -/
@[artikel "2:194" 4, artikel "2:194" 5]
inductive RegisterlezerBv where
  | aandeelhouder
  | vruchtgebruikerOfPandhouder (metVergaderrecht : Bool)
  | certificaathouder (metVergaderrecht : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:194 lid 5: hij mag het register inzien; de gegevens over niet volgestorte aandelen mag iedereen zien. -/
@[artikel "2:194" 5]
def RegisterlezerBv.magInzien (l : RegisterlezerBv) (nietVolgestort : Bool) : Bool := nietVolgestort || match l with
  | .aandeelhouder => true
  | .vruchtgebruikerOfPandhouder v | .certificaathouder v => v
  | .buitenstaander => false

/-- Art. 2:194 lid 4: hij krijgt gratis een uittreksel over zijn eigen recht. Een certificaathouder alleen met vergaderrecht. -/
@[artikel "2:194" 4]
def RegisterlezerBv.uittreksel : RegisterlezerBv → Bool
  | .aandeelhouder | .vruchtgebruikerOfPandhouder _ => true
  | .certificaathouder v => v
  | .buitenstaander => false

/-- **Een bv kent haar certificaathouders, een nv niet.** Hebben zij vergaderrecht, dan horen zij in het register en mogen zij het inzien. Wie aan een verplichting is ontsnapt, wordt ook genoteerd, zodat een koper dat ziet. -/
theorem art2_194_certificaten (n : Bool) : RegisterregelBv.volledig {} = true ∧ RegisterregelBv.volledig { certificaathouders := [none] } = false ∧ RegisterregelBv.volledig { certificaathouders := [some {}] } = true ∧
    RegisterregelBv.volledig { certificaathouders := [some {}, some { naamEnAdres := false }] } = false ∧ RegisterregelBv.volledig { certificaathouders := [some { datumVergaderrecht := false }] } = false ∧
    RegisterregelBv.volledig { certificaathouders := [some { datumErkenningOfBetekening := false }] } = false ∧ RegisterregelBv.volledig { nietGebondenVermeld := some false } = false ∧ RegisterregelBv.volledig { soort := false } = false ∧
    RegisterregelBv.volledig { basis := { gestortBedrag := false } } = false ∧ (RegisterlezerBv.certificaathouder true).magInzien false = true ∧ (RegisterlezerBv.certificaathouder false).magInzien false = false ∧ (RegisterlezerBv.certificaathouder false).uittreksel = false ∧
    (RegisterlezerBv.certificaathouder true).uittreksel = true ∧ (RegisterlezerBv.vruchtgebruikerOfPandhouder false).uittreksel = true ∧ (RegisterlezerBv.vruchtgebruikerOfPandhouder n).magInzien false = n ∧ RegisterlezerBv.buitenstaander.magInzien n = n ∧ RegisterlezerBv.aandeelhouder.magInzien n = true ∧
    RegisterlezerBv.buitenstaander.uittreksel = false := by cases n <;> decide

/-! ## Uitgifte en levering (art. 2:196–2:196c) -/

/-- Art. 2:196 lid 1: aan de vorm van uitgifte of levering is voldaan. De lichtere vorm voor beursaandelen (art. 2:86c) bestaat voor de bv niet, ook niet als zij is genoteerd: art. 2:187 noemt art. 2:86c niet. -/
@[artikel "2:196" 1]
def art2_196_vormGoed (l : Aandelenlevering) : Bool := ({ l with notering := .geen, spoedigGenoteerd := false } : Aandelenlevering).vormGoed

/-- Art. 2:196a lid 1: de verkrijger kan de rechten uit het aandeel uitoefenen: na erkenning, betekening of inschrijving, of als de bv zelf partij was. -/
@[artikel "2:196a" 1]
def art2_196a_rechtenUitoefenen (l : Aandelenlevering) : Bool := ({ l with notering := .geen, spoedigGenoteerd := false } : Aandelenlevering).rechtenUitoefenen

-- Art. 2:196 lid 2 en 2:196a lid 2 en 3 luiden als art. 2:86 lid 2 en 2:86a lid 2 en 3.
attribute [artikel "2:196" 2] art2_86_lid2_volledig
attribute [artikel "2:196a" 2] Erkenningswijze.plichtNagekomen art2_86a_lid2_erkenningsdatum
attribute [artikel "2:196a" 3] art2_86a_lid3_tegenwerpelijk

/-- Art. 2:196b en 2:196c: de erkenning of betekening is geldig. Voor een aandeel is een notarieel afschrift nodig; voor een certificaat met vergaderrecht volstaat een afschrift van de akte van levering. Een uittreksel
noemt art. 2:196c niet; dit model maakt dat onderscheid niet. -/
@[artikel "2:196a" 2, artikel "2:196b" 1, artikel "2:196b" 2, artikel "2:196b" 3, artikel "2:196c"]
def Erkenningswijze.geldigBv (e : Erkenningswijze) (certificaat : Bool) : Bool := match e with
  | .opAfschrift s g => (certificaat && g) || (Erkenningswijze.opAfschrift s g).geldig
  | .betekening s => certificaat || (Erkenningswijze.betekening s).geldig
  | e => e.geldig

/-- Art. 2:196c met 2:196a lid 1: de verkrijger van een certificaat kan de rechten daaruit tegenover de vennootschap uitoefenen. Hangt er vergaderrecht aan, dan pas na erkenning of betekening, of als de vennootschap partij was. Een notariële akte
is niet nodig: art. 2:196c noemt art. 2:196 niet. Zonder vergaderrecht stelt de titel geen eis. -/
@[artikel "2:196c", artikel "2:196a" 1]
def art2_196c_rechtenUitoefenen (vergaderrecht vennootschapPartij : Bool) (erkenning : Option Erkenningswijze) : Bool :=
  !vergaderrecht || vennootschapPartij || erkenning.any (·.geldigBv true)

/-- **Wie een certificaat met vergaderrecht koopt, mag de zaal pas in als de bv de overdracht kent**, maar een kopie van een onderhandse akte is genoeg. Bij een aandeel is dat te weinig. -/
theorem art2_196c_zaal : let kopie : Option Erkenningswijze := some (.opAfschrift .gewoonAfschrift true)
    art2_196c_rechtenUitoefenen true false none = false ∧ art2_196c_rechtenUitoefenen true false kopie = true ∧ art2_196c_rechtenUitoefenen true true none = true ∧ art2_196c_rechtenUitoefenen false false none = true ∧
    art2_196c_rechtenUitoefenen true false (some (.opAfschrift .gewoonAfschrift false)) = false ∧ art2_196a_rechtenUitoefenen { notarieel := true, erkenning := kopie } = false := by decide

/-- **Aandelen in een bv gaan altijd langs de notaris, zelfs als zij op de beurs staan**; bij een nv valt die eis dan weg. Daarna moet de bv het nog weten voordat de koper kan stemmen. -/
theorem art2_196_notaris (n : Notering) : let e : Option Erkenningswijze := some .inAkte
    let i : Option Erkenningswijze := some (.eigenBeweging true false true)
    art2_196_vormGoed { notering := n, erkenning := e } = false ∧ Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, erkenning := e } = true ∧ art2_196_vormGoed { notering := n, notarieel := true } = true ∧
    art2_196_vormGoed { handeling := .uitgifte true } = true ∧ art2_196_vormGoed { notering := n, handeling := .uitgifte false } = false ∧ art2_196_vormGoed { spoedigGenoteerd := true, vennootschapPartij := true } = false ∧
    art2_196a_rechtenUitoefenen { notering := n, notarieel := true } = false ∧ art2_196a_rechtenUitoefenen { notering := n, notarieel := true, erkenning := i } = true ∧
    art2_196a_rechtenUitoefenen { notering := n, erkenning := i } = false ∧ art2_196a_rechtenUitoefenen { spoedigGenoteerd := true, erkenning := e } = false ∧
    art2_86_lid2_volledig [{ rechtspersoon := true, vermeld := [.naam] }] [.titelEnVerkrijging, .aantalEnSoort, .vennootschap] = false := by cases n <;> decide

/-- **Voor een certificaat is een gewone kopie genoeg, voor een aandeel niet.** Wie de overdracht niet laat inschrijven, kan haar niet inroepen tegen wie op het register vertrouwde. -/
theorem art2_196c_kopie (b : Bool) : (Erkenningswijze.opAfschrift .gewoonAfschrift true).geldigBv true = true ∧ (Erkenningswijze.opAfschrift .gewoonAfschrift true).geldigBv false = false ∧ (Erkenningswijze.opAfschrift .notarieelAfschrift false).geldigBv true = false ∧ (Erkenningswijze.opAfschrift .notarieelAfschrift true).geldigBv false = true ∧
    (Erkenningswijze.betekening .gewoonAfschrift).geldigBv true = true ∧ (Erkenningswijze.betekening .gewoonAfschrift).geldigBv false = false ∧ (Erkenningswijze.betekening .notarieelAfschrift).geldigBv false = true ∧ (Erkenningswijze.eigenBeweging true true b).geldigBv b = false ∧ Erkenningswijze.inAkte.geldigBv b = true ∧
    (Erkenningswijze.eigenBeweging true false false).plichtNagekomen = false ∧ art2_86a_lid3_tegenwerpelijk false true true { kende := true } = false := by cases b <;> decide

/-! ## Vorige houders, gelijke behandeling en certificaten aan toonder (art. 2:199, 2:201 en 2:202) -/

-- Art. 2:199 en 2:201 luiden als art. 2:90 en 2:92; in 2:201 lid 3 kan een bijzonder recht ook aan een aanduiding hangen.
attribute [artikel "2:199" 1] art2_90_blijftAansprakelijk
attribute [artikel "2:199" 2] art2_90_lid2_verhaal
attribute [artikel "2:201" 1] art2_92_verdeling
attribute [artikel "2:201" 2] art2_92_lid2_verschilMag
attribute [artikel "2:201" 3] art2_92_lid3_bijzonderRecht

/-- Art. 2:202: certificaten aan toonder mogen niet worden uitgegeven. "Indien in strijd hiermede is gehandeld", slapen de rechten van het aandeel zolang er een uitstaat. Uitkomst: (uitgifte van dit certificaat mag, rechten van het aandeel uit te
oefenen). Art. 2:92b stelt die voorwaarde niet. `inStrijdUitgegeven`: het is uitgegeven toen dat niet mocht. -/
@[artikel "2:202"]
def art2_202_certificaat (aanToonder staatUit inStrijdUitgegeven : Bool) : Bool × Bool := (!aanToonder, !(aanToonder && staatUit && inStrijdUitgegeven))

/-- **Een oud toondercertificaat van voor het verbod legt een bv-aandeel niet stil, een nv-aandeel wel.** De nv-tekst kijkt alleen of het certificaat uitstaat. -/
theorem art2_202_oudCertificaat : art2_202_certificaat true true false = (false, true) ∧ art2_202_certificaat true true true = (false, false) ∧ art2_92b_certificaat true true = (false, false) ∧ art2_202_certificaat true false true = (false, true) ∧
    art2_202_certificaat false true true = (true, true) := by decide

/-- **Wie niet volgestorte bv-aandelen verkoopt, blijft nog een jaar na zijn ontslag aanspreekbaar**, en omdat bij een bv de hele storting kan worden uitgesteld, kan dat om het volle nominale bedrag gaan. -/
theorem art2_199_volleBedrag (n : Nat) : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 1⟩) = true ∧ art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 2⟩) = false ∧ art2_90_lid2_verhaal (n - art2_191_direct n n) n = (0, n) := by
  refine ⟨by decide +kernel, by decide +kernel, by simp [art2_90_lid2_verhaal, art2_191_direct]⟩

/-- **Gelijke aandelen, gelijke rechten, ook in een bv.** Een voorrecht moet in de statuten staan. -/
theorem art2_201_gelijk : art2_92_verdeling 900 [100, 200] none = [300, 600] ∧ art2_92_lid2_verschilMag true = false ∧ art2_92_lid3_bijzonderRecht false true = false := by decide

end Wetgeving.BurgerlijkWetboek
