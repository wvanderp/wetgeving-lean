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
  /-- De last is hem niet tegen zijn wil opgelegd. -/
  stemdeIn : Bool := true
  /-- De last wordt pas van kracht door een besluit van dit aangewezen orgaan; `Bool`: het is genomen. -/
  naBesluitVan : Option (Vennootschapsorgaan × Bool) := none
  /-- Dit door de statuten aangewezen orgaan gaf hem ontheffing. -/
  ontheffingDoor : Option Vennootschapsorgaan := none
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 1 en 2: hij is aan de last gebonden. -/
@[artikel "2:192" 1, artikel "2:192" 2]
def Lastenregeling.bindt (l : Lastenregeling) : Bool := l.stemdeIn && l.naBesluitVan.all (fun (o, genomen) => o.orgaan && genomen) && !l.ontheffingDoor.any (·.orgaan)

/-- **De statuten van een bv kunnen je verplichten de vennootschap geld te lenen, die van een nv niet.** Bij een nv is de storting de enige plicht die tegen iemands wil kan (art. 2:81). Wie niet instemde, zit er ook bij de bv niet aan vast. -/
theorem art2_192_lenen : Lastenregeling.bindt { last := .verbintenis } = true ∧ Lastenregeling.bindt { last := .verbintenis, stemdeIn := false } = false ∧ art2_81_kanOpleggen .overig false = false ∧
    Lastenregeling.bindt { last := .eis, naBesluitVan := some (.bestuur, false) } = false ∧ Lastenregeling.bindt { last := .eis, naBesluitVan := some (.bestuur, true) } = true ∧ Lastenregeling.bindt { last := .eis, naBesluitVan := some (.buitenstaander, true) } = false ∧
    Lastenregeling.bindt { last := .aanbieden, ontheffingDoor := some .algemeneVergadering } = false ∧ Lastenregeling.bindt { last := .aanbieden, ontheffingDoor := some .buitenstaander } = true := by decide

/-- Welke prijs een aandeelhouder krijgt als hij aandelen moet aanbieden of verkopen. -/
@[artikel "2:192" 3, artikel "2:195" 4]
inductive Prijsregeling where
  /-- De waarde volgens een of meer onafhankelijke deskundigen. -/
  | deskundigen
  /-- Een andere regel in de statuten, zoals de boekwaarde. `opgedrongen`: hem tegen zijn wil opgelegd. -/
  | afwijkend (opgedrongen : Bool) (prijs : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:192 lid 3 en 2:195 lid 4: de prijs voor deze aandeelhouder. Een opgedrongen afwijkende regel bindt hem niet; dan geldt de waarde volgens deskundigen. -/
@[artikel "2:192" 3, artikel "2:192a" 1, artikel "2:195" 4]
def Prijsregeling.prijs (p : Prijsregeling) (waarde : Nat) : Nat := match p with
  | .deskundigen => waarde
  | .afwijkend opgedrongen b => if opgedrongen then waarde else b

/-- **Een "bad leaver" die instemde met de boekwaarde, krijgt de boekwaarde.** Wie nee zei, krijgt wat zijn aandelen waard zijn. Bij een nv is de waarde altijd het minimum (art. 2:87a lid 3): een regel met een andere prijs is daar ongeldig. -/
theorem art2_192_badLeaver (w b : Nat) : (Prijsregeling.afwijkend false b).prijs w = b ∧ (Prijsregeling.afwijkend true b).prijs w = w ∧ Prijsregeling.deskundigen.prijs w = w ∧ Blokkeringsregeling.toelaatbaar { deskundigenprijs := false } = false := ⟨rfl, rfl, rfl, by decide⟩

/-- Een aandeelhouder van een bv die een last niet nakomt of niet aan een eis voldoet. -/
@[artikel "2:192" 4, artikel "2:192" 5]
structure SchorsingBv where
  last : Lastenregeling
  nietNagekomen : Bool := true
  /-- De statuten schorten stem, uitkering of vergaderrecht op. -/
  statutenSchortenOp : Bool := true
  /-- De dag waarop hij vroeg om kopers voor al zijn aandelen, en die waarop de bv hen aanwees. -/
  verzocht : Option Dag := none
  aangewezen : Option Dag := none
  /-- Zonder hem kan nog ten minste één ander stemmen. -/
  anderKanStemmen : Bool := true
  /-- Bij een aanbiedingsplicht: er zijn kopers. -/
  gegadigden : Bool := true
  /-- De statuten geven de bv een onherroepelijke volmacht na een redelijke termijn, en die is voorbij. -/
  volmachtNaTermijn : Bool := false
  deriving DecidableEq, Repr

/-- Drie maanden na het verzoek zijn er geen kopers aangewezen (art. 2:192 lid 4 en 2:192a lid 1). -/
@[artikel "2:192" 4, artikel "2:192a" 1]
def drieMaandenZonderKoper (verzocht aangewezen : Option Dag) (op : Dag) : Bool := verzocht.any fun d => decide (Kalender.maandenLater d 3 < op) && !aangewezen.any (· ≤ Kalender.maandenLater d 3)

/-- Art. 2:192 lid 5: hij is onherroepelijk ontheven van zijn plicht om aan te bieden: er is niemand die de aandelen kan overnemen. -/
@[artikel "2:192" 5]
def SchorsingBv.ontheven (s : SchorsingBv) : Bool := s.last.last == .aanbieden && !s.gegadigden

/-- Art. 2:192 lid 4 en 5: zijn rechten zijn op deze dag opgeschort. Dat vervalt als niemand meer zou kunnen stemmen, als hij is ontheven, en, als hij niet hoeft aan te bieden, na drie maanden zonder koper. -/
@[artikel "2:192" 4, artikel "2:192" 5]
def SchorsingBv.opgeschort (s : SchorsingBv) (op : Dag) : Bool :=
  s.statutenSchortenOp && s.last.bindt && s.nietNagekomen && s.anderKanStemmen && !s.ontheven && (s.last.last == .aanbieden || !drieMaandenZonderKoper s.verzocht s.aangewezen op)

/-- Art. 2:192 lid 5: de bv kan de aandelen namens hem aanbieden en leveren, ook als hij failliet is of in de schuldsanering zit (`_failliet`). -/
@[artikel "2:192" 5]
def SchorsingBv.bvGevolmachtigd (s : SchorsingBv) (_failliet : Bool) : Bool := s.last.last == .aanbieden && s.last.bindt && s.nietNagekomen && s.volmachtNaTermijn && s.gegadigden

vereist Faillissementswet voor SchorsingBv.bvGevolmachtigd omdat "art. 2:192 lid 5: de schuldsaneringsregeling natuurlijke personen"

/-- **Een aandeelhouder kan op slot worden gezet, maar niet voor altijd en niet allemaal tegelijk.** Zijn alle aandeelhouders in gebreke, dan kan toch iemand stemmen. Bij een nv ontbreekt die laatste regel. -/
theorem art2_192_opSlot : let d := Datum.nr ⟨2026, 9, 1⟩; let s : SchorsingBv := { last := { last := .eis } }
    s.opgeschort d = true ∧ ({ s with verzocht := some d } : SchorsingBv).opgeschort (Datum.nr ⟨2026, 12, 1⟩) = true ∧ ({ s with verzocht := some d } : SchorsingBv).opgeschort (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ s with verzocht := some d, aangewezen := some (Datum.nr ⟨2026, 12, 1⟩) } : SchorsingBv).opgeschort (Datum.nr ⟨2026, 12, 2⟩) = true ∧ ({ s with verzocht := some d, aangewezen := some (Datum.nr ⟨2026, 12, 2⟩) } : SchorsingBv).opgeschort (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ s with anderKanStemmen := false } : SchorsingBv).opgeschort d = false ∧ ({ s with nietNagekomen := false } : SchorsingBv).opgeschort d = false ∧ ({ s with statutenSchortenOp := false } : SchorsingBv).opgeschort d = false ∧ ({ s with last := { last := .eis, stemdeIn := false } } : SchorsingBv).opgeschort d = false ∧
    ({ s with gegadigden := false } : SchorsingBv).opgeschort d = true := by decide +kernel

/-- **Moet je je aandelen aanbieden en treuzel je, dan verkoopt de bv ze voor je**, ook als je failliet bent. Wil niemand ze hebben, dan ben je voorgoed van de plicht af. -/
theorem art2_192_treuzelen (f : Bool) (d : Dag) : let s : SchorsingBv := { last := { last := .aanbieden }, volmachtNaTermijn := true }
    s.bvGevolmachtigd f = true ∧ ({ s with volmachtNaTermijn := false } : SchorsingBv).bvGevolmachtigd f = false ∧ ({ s with gegadigden := false } : SchorsingBv).bvGevolmachtigd f = false ∧ ({ s with gegadigden := false } : SchorsingBv).opgeschort d = false ∧ s.ontheven = false ∧
    ({ s with verzocht := some 0 } : SchorsingBv).opgeschort 5000 = true ∧ ({ s with nietNagekomen := false } : SchorsingBv).bvGevolmachtigd f = false ∧ ({ s with last := { last := .eis } } : SchorsingBv).bvGevolmachtigd f = false ∧ ({ s with last := { last := .aanbieden, stemdeIn := false } } : SchorsingBv).bvGevolmachtigd f = false := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, by decide +kernel, rfl, rfl, rfl⟩
  simp [SchorsingBv.opgeschort, SchorsingBv.ontheven]

/-- Art. 2:192a: een aandeelhouder die niet aan een last (lid 1) of prijsregel (lid 2) is gebonden, kan zijn aandelen op deze dag aan een ander overdragen die er dan ook niet aan is gebonden: overdracht was anders (vrijwel) onmogelijk, drie maanden na zijn verzoek
was er geen koper, en het is binnen zes maanden daarna. -/
@[artikel "2:192a" 1, artikel "2:192a" 2]
def art2_192a_vrij (zelfGebonden uiterstBezwaarlijk : Bool) (verzocht aangewezen : Option Dag) (op : Dag) : Bool :=
  !zelfGebonden && uiterstBezwaarlijk && drieMaandenZonderKoper verzocht aangewezen op && verzocht.any fun d => decide (op ≤ Kalender.maandenLater (Kalender.maandenLater d 3) 6)

/-- **Wie nee zei tegen een nieuwe verplichting, moet zijn aandelen nog wel kunnen verkopen.** Vindt de bv in drie maanden geen koper, dan heeft hij een half jaar om ze zonder die last aan een ander over te doen. -/
theorem art2_192a_halfJaar : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_192a_vrij false true (some d) none (Datum.nr ⟨2026, 12, 1⟩) = false ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2026, 12, 2⟩) = true ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2027, 6, 1⟩) = true ∧ art2_192a_vrij false true (some d) none (Datum.nr ⟨2027, 6, 2⟩) = false ∧
    art2_192a_vrij true true (some d) none (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false false (some d) none (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false true (some d) (some d) (Datum.nr ⟨2026, 12, 2⟩) = false ∧ art2_192a_vrij false true none none d = false := by decide +kernel

/-! ## Het register (art. 2:194) -/

/-- Een inschrijving in het aandeelhoudersregister van een bv. -/
@[artikel "2:194" 1, artikel "2:194" 2]
structure RegisterregelBv where
  /-- Wat ook in het register van een nv staat (art. 2:85). -/
  basis : Registerregel := {}
  /-- De soort of aanduiding van de aandelen. -/
  soort : Bool := true
  /-- Hij is niet gebonden aan een last van art. 2:192 lid 1; `some b`: dat is wel of niet vermeld. -/
  nietGebondenVermeld : Option Bool := none
  /-- Er zijn certificaathouders met vergaderrecht; `some b`: zij staan er wel of niet in, met de twee data. -/
  certificaathoudersVermeld : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:194 lid 1 en 2: het register is op dit punt volledig. -/
@[artikel "2:194" 1, artikel "2:194" 2]
def RegisterregelBv.volledig (r : RegisterregelBv) : Bool := r.basis.volledig && r.soort && r.nietGebondenVermeld.getD true && r.certificaathoudersVermeld.getD true

/-- Art. 2:194 lid 3: wie in het register hoort, geeft het bestuur tijdig de gegevens; het bestuur kan hem niet verwijten dat zij ontbreken als hij dat deed. Uitkomst: wie tekortschoot. -/
@[artikel "2:194" 2, artikel "2:194" 3]
def art2_194_lid3_tekort (gegevensOpTijd : Bool) (r : RegisterregelBv) : Option Vennootschapsorgaan := if r.volledig then none else if gegevensOpTijd then some .bestuur else some .buitenstaander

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
theorem art2_194_certificaten (n : Bool) : RegisterregelBv.volledig {} = true ∧ RegisterregelBv.volledig { certificaathoudersVermeld := some false } = false ∧ RegisterregelBv.volledig { nietGebondenVermeld := some false } = false ∧ RegisterregelBv.volledig { soort := false } = false ∧
    RegisterregelBv.volledig { basis := { gestortBedrag := false } } = false ∧ (RegisterlezerBv.certificaathouder true).magInzien false = true ∧ (RegisterlezerBv.certificaathouder false).magInzien false = false ∧ (RegisterlezerBv.certificaathouder false).uittreksel = false ∧
    (RegisterlezerBv.certificaathouder true).uittreksel = true ∧ (RegisterlezerBv.vruchtgebruikerOfPandhouder false).uittreksel = true ∧ (RegisterlezerBv.vruchtgebruikerOfPandhouder n).magInzien false = n ∧ RegisterlezerBv.buitenstaander.magInzien n = n ∧ RegisterlezerBv.aandeelhouder.magInzien n = true ∧
    RegisterlezerBv.buitenstaander.uittreksel = false ∧ art2_194_lid3_tekort true { soort := false } = some .bestuur ∧ art2_194_lid3_tekort false { soort := false } = some .buitenstaander ∧ art2_194_lid3_tekort false {} = none := by cases n <;> decide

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

/-- Art. 2:196b en 2:196c: de erkenning of betekening is geldig. Voor een aandeel is een notarieel afschrift nodig; voor een certificaat met vergaderrecht volstaat een afschrift van de akte van levering. -/
@[artikel "2:196a" 2, artikel "2:196b" 1, artikel "2:196b" 2, artikel "2:196b" 3, artikel "2:196c"]
def Erkenningswijze.geldigBv (e : Erkenningswijze) (certificaat : Bool) : Bool := match e with
  | .opAfschrift s g => (certificaat && g) || (Erkenningswijze.opAfschrift s g).geldig
  | .betekening s => certificaat || (Erkenningswijze.betekening s).geldig
  | e => e.geldig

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

-- Art. 2:199, 2:201 en 2:202 luiden als art. 2:90, 2:92 en 2:92b, met "soort of aanduiding" waar de nv alleen "soort" kent.
attribute [artikel "2:199" 1] art2_90_blijftAansprakelijk
attribute [artikel "2:199" 2] art2_90_lid2_verhaal
attribute [artikel "2:201" 1] art2_92_verdeling
attribute [artikel "2:201" 2] art2_92_lid2_verschilMag
attribute [artikel "2:201" 3] art2_92_lid3_bijzonderRecht
attribute [artikel "2:202"] art2_92b_certificaat

/-- **Wie niet volgestorte bv-aandelen verkoopt, blijft nog een jaar na zijn ontslag aanspreekbaar**, en omdat bij een bv de hele storting kan worden uitgesteld, kan dat om het volle nominale bedrag gaan. -/
theorem art2_199_volleBedrag (n : Nat) : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 1⟩) = true ∧ art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 2⟩) = false ∧ art2_90_lid2_verhaal (n - art2_191_direct n n) n = (0, n) := by
  refine ⟨by decide +kernel, by decide +kernel, by simp [art2_90_lid2_verhaal, art2_191_direct]⟩

/-- **Gelijke aandelen, gelijke rechten, ook in een bv.** Een voorrecht moet in de statuten staan, en achter een certificaat aan toonder slaapt het aandeel. -/
theorem art2_201_gelijk : art2_92_verdeling 900 [100, 200] none = [300, 600] ∧ art2_92_lid2_verschilMag true = false ∧ art2_92_lid3_bijzonderRecht false true = false ∧ art2_92b_certificaat true true = (false, false) ∧ art2_92b_certificaat false true = (true, true) := by decide

end Wetgeving.BurgerlijkWetboek
