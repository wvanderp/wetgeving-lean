import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen

/-!
# Burgerlijk Wetboek Boek 1, titel 14: ouderlijk gezag (art. 1:245–1:253y)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Gezin.gezag` rekent uit wie van rechtswege het gezag heeft. De toetsen waarmee de rechter een verzoek om gezag beoordeelt, verschillen per artikel;
`Gezagsverzoek.toets` zet ze naast elkaar.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Algemeen (art. 1:245–1:250) -/

/-- Art. 1:245 lid 1: ieder kind hoort onder gezag te staan. Lid 4: het gezag gaat over de persoon, het vermogen en de vertegenwoordiging. -/
@[artikel "1:245" 1, artikel "1:245" 4]
inductive Gezagsonderdeel where
  | persoon
  | bewindOverVermogen
  | vertegenwoordiging
  deriving DecidableEq, Repr

/-- Art. 1:246: onbevoegd is wie minderjarig is, onder curatele staat of door een blijvende stoornis het gezag niet kan uitoefenen. -/
@[artikel "1:246"]
def art1_246_onbevoegd (geboren op : Datum) (curatelen : List Curatele := []) (stoornis tijdelijk meerderjarigVerklaard : Bool := false) : Bool :=
  art1_233_minderjarig geboren op meerderjarigVerklaard || staatOnderCuratele curatelen op.nr || (stoornis && !tijdelijk)

/-- **Curatele wegens drank- of drugsmisbruik kost net zo goed het gezag als curatele wegens een stoornis**: art. 1:246 maakt geen onderscheid, art. 1:204 lid 5 (erkenning) wel. -/
theorem art1_246_curatele (geboren op : Datum) (c : Curatele) (h : staatOnderCuratele [c] op.nr = true) : art1_246_onbevoegd geboren op [c] = true := by
  simp [art1_246_onbevoegd, h]

/-- Art. 1:247 lid 1 en 2 en 1:248: de verzorgingsplicht; geestelijk of lichamelijk geweld en vernedering horen daar niet bij, voor ouder, voogd en iedere andere verzorger. -/
@[artikel "1:247" 1, artikel "1:247" 2, artikel "1:248"]
def art1_247_geoorloofd (geestelijkGeweld lichamelijkGeweld vernederend : Bool) : Bool := !(geestelijkGeweld || lichamelijkGeweld || vernederend)

/-- Hoe het samenleven van de ouders eindigt. -/
@[artikel "1:247" 4]
inductive Ouderseinde where
  | dood
  | scheiding
  | tafelEnBed
  /-- Niet getrouwde ouders met gezamenlijk gezag door erkenning of aantekening. -/
  | samenleving
  deriving DecidableEq, Repr

/-- Art. 1:247 lid 4: het kind houdt recht op gelijkwaardige verzorging door beide ouders, behalve als een van hen is overleden. Lid 3: ieder bevordert de band met de ander. Lid 5: van gelijkwaardigheid
wijken de ouders alleen af voor en zolang er praktische belemmeringen zijn. -/
@[artikel "1:247" 3, artikel "1:247" 4, artikel "1:247" 5]
def art1_247_gelijkwaardig (gezamenlijkGezag : Bool) (e : Ouderseinde) (belemmeringNu afgesproken : Bool := false) : Bool :=
  gezamenlijkGezag && e != .dood && !(belemmeringNu && afgesproken)

/-- **Praktische bezwaren alleen zijn niet genoeg om het kind bij één ouder te laten opgroeien.** Het recht op gelijkwaardige verzorging wijkt pas
als de ouders de afwijking hebben afgesproken, en alleen zolang de belemmering er is. -/
theorem art1_247_afspraakNodig (e : Ouderseinde) (h : e ≠ .dood) (b a : Bool) : art1_247_gelijkwaardig true e b a = false ↔ b = true ∧ a = true := by
  cases e <;> cases b <;> cases a <;> simp_all [art1_247_gelijkwaardig]

/-- Art. 1:247a: ongehuwde ouders met gezamenlijk gezag die uit elkaar gaan, maken een ouderschapsplan. Bij scheiding volgt die plicht uit art. 815 van het Wetboek van Burgerlijke Rechtsvordering zelf. -/
@[artikel "1:247a"]
def art1_247a_plan (gezamenlijkGezag : Bool) (e : Ouderseinde) : Bool := gezamenlijkGezag && e == .samenleving

vereist WetboekVanBurgerlijkeRechtsvordering art "815" voor art1_247a_plan omdat "art. 1:247a: de inhoud van het ouderschapsplan"

/-- Art. 1:249: de minderjarige houdt rekening met de bevoegdheden van wie het gezag heeft en met de belangen van zijn huisgenoten. Een sanctie noemt de wet niet. -/
@[artikel "1:249"]
inductive Rekeninghouden where
  | bevoegdhedenVanGezag
  | belangenVanHuisgenoten
  deriving DecidableEq, Repr

/-- Wie een bijzondere curator benoemt. -/
@[artikel "1:250" 1, artikel "1:250" 2]
inductive CuratorBenoemer where
  | rechtbank
  | kantonrechter
  | rechterVanDeZaak
  | kinderrechter
  deriving DecidableEq, Repr

/-- Art. 1:250: een bijzondere curator bij belangenstrijd met ouder of voogd, als de rechter dat nodig vindt. Lid 2: altijd bij een verzoek naar art. 1:242a (de ene ouder verdacht van doding van de andere). -/
@[artikel "1:250" 1, artikel "1:250" 2]
def art1_250_benoemer (verzoek242a belangenstrijd noodzakelijk zaakAanhangig overVermogen : Bool) : Option CuratorBenoemer :=
  if verzoek242a then some .kinderrechter
  else if !(belangenstrijd && noodzakelijk) then none
  else if zaakAanhangig then some .rechterVanDeZaak else if overVermogen then some .kantonrechter else some .rechtbank

/-! ## Gezag van rechtswege (art. 1:251–1:253b, 1:253aa, 1:253q en 1:253sa) -/

/-- Wie gezag kan hebben. -/
@[artikel "1:245" 3, artikel "1:245" 5]
inductive Gezagsdrager where
  /-- De moeder uit wie het kind is geboren. -/
  | moeder
  | andereOuder
  /-- De echtgenoot of partner van de moeder die geen ouder is. -/
  | partnerNietOuder
  deriving DecidableEq, Repr

/-- De akte van erkenning, voor zover van belang voor het gezag. -/
@[artikel "1:251b" 1, artikel "1:251b" 2]
structure Erkenningsakte where
  /-- Lid 2 onder a: beiden verklaren dat de moeder alleen het gezag heeft. -/
  verklaringMoederAlleen : Bool := false
  /-- Lid 2 onder b: vervangende toestemming van de rechtbank (art. 1:204 lid 3 en 4). -/
  vervangendeToestemming : Bool := false
  /-- Lid 1 onder a. -/
  voogdBelast : Bool := false
  /-- Lid 1 onder b. -/
  gezagOntbreekt : Bool := false
  /-- Lid 1 onder c. -/
  gezagMetEenAnder : Bool := false
  /-- Lid 1 onder d. -/
  erkennerHadEerderGezag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:251b: erkenning geeft gezamenlijk gezag, tenzij een van de zes uitzonderingen geldt. -/
@[artikel "1:251b" 1, artikel "1:251b" 2]
def Erkenningsakte.gezamenlijk (e : Erkenningsakte) : Bool :=
  !(e.voogdBelast || e.gezagOntbreekt || e.gezagMetEenAnder || e.erkennerHadEerderGezag || e.verklaringMoederAlleen || e.vervangendeToestemming)

/-- De band tussen de ouders. -/
@[artikel "1:251" 1, artikel "1:251" 2, artikel "1:253aa" 1, artikel "1:253aa" 2, artikel "1:253b" 1]
inductive Ouderrelatie where
  /-- Alleen het moederschap van de geboortemoeder staat vast; `partner`: het kind is tijdens haar huwelijk of partnerschap geboren met iemand die geen ouder is. -/
  | eenOuder (partner : Bool)
  /-- Gehuwd of geregistreerde partners. -/
  | gehuwdOfPartners
  /-- Dat geweest: het gezamenlijk gezag blijft. -/
  | gescheiden
  /-- Nooit gehuwd: `erkend` bij erkenning, `aantekening` als in het gezagsregister gezamenlijk gezag is aangetekend (art. 1:252). -/
  | ongehuwd (erkend : Option Erkenningsakte) (aantekening : Bool)
  deriving DecidableEq, Repr

/-- Een gezin, met wie er onbevoegd is tot het gezag (art. 1:246). -/
structure Gezin where
  relatie : Ouderrelatie
  moederOnbevoegd : Bool := false
  anderOnbevoegd : Bool := false
  deriving DecidableEq, Repr

/-- Wie het gezag zou hebben als iedereen bevoegd was. -/
@[artikel "1:251" 1, artikel "1:251" 2, artikel "1:251b" 1, artikel "1:252" 1, artikel "1:253aa" 1, artikel "1:253aa" 2, artikel "1:253b" 1, artikel "1:253sa" 1, artikel "1:253sa" 2]
def Ouderrelatie.dragers : Ouderrelatie → List Gezagsdrager
  | .eenOuder partner => if partner then [.moeder, .partnerNietOuder] else [.moeder]
  | .gehuwdOfPartners | .gescheiden => [.moeder, .andereOuder]
  | .ongehuwd erkend aantekening => if erkend.any (·.gezamenlijk) || aantekening then [.moeder, .andereOuder] else [.moeder]

/-- Het gezag van rechtswege. Art. 1:253q lid 1: is een van twee onbevoegd, dan heeft de ander het alleen. Art. 1:253b lid 1 en 2: een onbevoegde alleenstaande moeder krijgt het pas als zij
bevoegd wordt en er dan niemand anders is. Een lege lijst betekent dat de rechter moet voorzien. -/
@[artikel "1:253b" 1, artikel "1:253b" 2, artikel "1:253q" 1]
def Gezin.gezag (g : Gezin) : List Gezagsdrager :=
  g.relatie.dragers.filter fun d => match d with
    | .moeder => !g.moederOnbevoegd
    | .andereOuder | .partnerNietOuder => !g.anderOnbevoegd

/-- **Wie erkent, heeft sinds 2023 meteen gezag; wie dat met vervangende toestemming van de rechtbank doet niet**, ook niet als die toestemming juist het belang van het kind diende. Hij moet daarna apart om gezag vragen (art. 1:253c). -/
theorem art1_251b_vervangend :
    ({ relatie := .ongehuwd (some {}) false } : Gezin).gezag = [.moeder, .andereOuder] ∧
      ({ relatie := .ongehuwd (some { vervangendeToestemming := true }) false } : Gezin).gezag = [.moeder] := by decide

/-- **Een vader wiens ouderschap de rechter vaststelt, heeft geen gezag**: art. 1:251b noemt alleen de erkenning. -/
theorem art1_251b_vaststelling : ({ relatie := .ongehuwd none false } : Gezin).gezag = [.moeder] := by decide

/-- **De echtgenote die geen moeder is, heeft wel gezag.** Art. 1:253sa geeft het haar van rechtswege, ook als art. 1:198 lid 1 onder b niet geldt omdat de donor bekend is. -/
theorem art1_253sa_geenOuder (d : Dag) :
    ({ geboren := d, partner := some .vrouw } : Geboortesituatie).tweedeOuder = none ∧ ({ relatie := .eenOuder true } : Gezin).gezag = [.moeder, .partnerNietOuder] := ⟨rfl, by decide⟩

/-- **Zolang een van de gezamenlijke gezagsdragers bevoegd is, blijft er gezag.** Alleen bij één drager, of als allebei onbevoegd zijn, ontstaat er een gat. -/
theorem art1_253q_gat (g : Gezin) (h : g.gezag = []) : g.moederOnbevoegd = true := by
  obtain ⟨r, m, a⟩ := g
  cases m <;> simp_all [Gezin.gezag]
  cases r <;> simp_all [Ouderrelatie.dragers] <;> split at h <;> simp_all

/-- Art. 1:252 lid 2: waarom de griffier de aantekening van gezamenlijk gezag weigert. -/
@[artikel "1:252" 2]
inductive Aantekeningsweigering where
  | onbevoegdMinderjarigOfCuratele
  | onbevoegdStoornis
  | gezagBeeindigdAndereHeeftHet
  | voogd
  | gezagOntbreekt
  | gezagMetEenAnder
  deriving DecidableEq, Repr

/-- Art. 1:252 lid 3: beroep alleen als de weigering steunt op een stoornis van de geestvermogens; de andere gronden zijn feiten die de griffier uit de registers haalt. -/
@[artikel "1:252" 3]
def Aantekeningsweigering.beroep : Aantekeningsweigering → Bool
  | .onbevoegdStoornis => true
  | _ => false

/-- Art. 1:252 lid 1: wie de aantekening kan vragen. Alleen samen, alleen zonder huwelijk of partnerschap, en niet als zij het gezag al eens samen hadden. -/
@[artikel "1:252" 1]
def art1_252_kanVragen (beideVragen gehuwdOfPartners gezamenlijkDoorErkenning alEerderGezamenlijk : Bool) : Bool :=
  beideVragen && !gehuwdOfPartners && !gezamenlijkDoorErkenning && !alEerderGezamenlijk

/-! ## Toetsen voor de rechter -/

/-- Hoe de rechter de belangen van het kind weegt. -/
structure Belangenweging where
  /-- Toewijzing is in het belang van het kind (wenselijk). -/
  wenselijk : Bool
  /-- Het belang van het kind verzet zich tegen toewijzing. -/
  verzet : Bool
  /-- Er is gegronde vrees dat de belangen van het kind bij toewijzing worden verwaarloosd. -/
  vreesVerwaarlozing : Bool
  /-- Onaanvaardbaar risico dat het kind klem of verloren raakt, zonder uitzicht op verbetering. -/
  klem : Bool := false
  /-- Alleenhoofdig gezag is anderszins noodzakelijk voor het kind. -/
  noodzakelijkAlleen : Bool := false
  deriving DecidableEq, Repr

/-- De weging spreekt zichzelf niet tegen: verwaarlozing is een vorm van verzet, en wat het belang zich tegen verzet is niet wenselijk. -/
def Belangenweging.samenhangend (b : Belangenweging) : Bool := (!b.vreesVerwaarlozing || b.verzet) && !(b.wenselijk && b.verzet)

/-- De vier maatstaven waarmee titel 14 een verzoek laat beoordelen, van streng naar soepel voor de verzoeker, en de klemtoets voor gezamenlijk gezag. -/
inductive Gezagstoets where
  /-- "Slechts ingewilligd, indien ... in het belang van het kind wenselijk". -/
  | alleenIndienWenselijk
  /-- "Slechts afgewezen, indien het belang van de minderjarige zich verzet". -/
  | tenzijVerzet
  /-- "Slechts afgewezen, indien gegronde vrees bestaat dat ... verwaarloosd". -/
  | tenzijVerwaarlozing
  /-- Gezamenlijk gezag, tenzij klem of verloren, of anderszins noodzakelijk. -/
  | klemcriterium
  deriving DecidableEq, Repr

def Gezagstoets.toewijzen (t : Gezagstoets) (b : Belangenweging) : Bool := match t with
  | .alleenIndienWenselijk => b.wenselijk
  | .tenzijVerzet => !b.verzet
  | .tenzijVerwaarlozing => !b.vreesVerwaarlozing
  | .klemcriterium => !(b.klem || b.noodzakelijkAlleen)

/-- **De toetsen lopen op in soepelheid**: wat langs de strengste komt, komt ook langs de volgende. -/
theorem Gezagstoets.volgorde (b : Belangenweging) (h : b.samenhangend = true) :
    (alleenIndienWenselijk.toewijzen b = true → tenzijVerzet.toewijzen b = true) ∧ (tenzijVerzet.toewijzen b = true → tenzijVerwaarlozing.toewijzen b = true) := by
  obtain ⟨w, v, r, k, n⟩ := b
  revert h; cases w <;> cases v <;> cases r <;> simp [Belangenweging.samenhangend, toewijzen]

/-- Wie het gezag heeft op het moment van een verzoek. -/
inductive HuidigGezag where
  | andereOuder
  | voogd
  | niemand
  deriving DecidableEq, Repr

/-- Verzoeken om (gezamenlijk) gezag in titel 14. -/
@[artikel "1:252" 3, artikel "1:253" 2, artikel "1:253b" 3, artikel "1:253b" 4, artikel "1:253b" 5, artikel "1:253c", artikel "1:253d", artikel "1:253g" 3, artikel "1:253q" 3, artikel "1:253q" 5,
  artikel "1:253t" 3]
inductive Gezagsverzoek where
  /-- Art. 1:252 lid 3: aantekening na een weigering wegens stoornis. -/
  | aantekeningNaWeigering
  /-- Art. 1:253 lid 2: na hertrouwen of verzoening is het gezag voor een van beiden niet herleefd. -/
  | naHertrouwen
  /-- Art. 1:253b lid 3–5: de moeder die bij de bevalling onbevoegd was. -/
  | moederNaOnbevoegdheid (h : HuidigGezag)
  /-- Art. 1:253c lid 1 en 2: gezamenlijk, terwijl de ander niet instemt. -/
  | gezamenlijkZonderInstemming
  /-- Art. 1:253c lid 3 en 4: de andere ouder wil het gezag alleen. -/
  | inPlaatsVan (h : HuidigGezag)
  /-- Art. 1:253d lid 1 en 2: de voorziening is weggevallen. Lid 4: `intussenAnder` als de andere ouder het gezag voor de beslissing van rechtswege kreeg. -/
  | naOntbreken (intussenAnder : Bool)
  /-- Art. 1:253g lid 3 en 4: de overlevende ouder na de dood van wie het gezag alleen had, ook als die een voogd had aangewezen. -/
  | overlevendeOuder
  /-- Art. 1:253h lid 3: binnen een jaar na het begin van de voogdij van een door de overledene aangewezen voogd. -/
  | binnenJaarNaAangewezenVoogd
  /-- Art. 1:253q lid 3: de andere ouder als de ouder met alleenhoofdig gezag onbevoegd is. -/
  | bijOnbevoegdheidAnder
  /-- Art. 1:253q lid 5: de weer bevoegde ouder. -/
  | weerBevoegd
  /-- Art. 1:253t lid 3: met een ander dan een ouder. -/
  | metEenAnder
  /-- Art. 1:282 lid 3: gezamenlijke voogdij. -/
  | gezamenlijkeVoogdij
  deriving DecidableEq, Repr

/-- De maatstaf per verzoek. -/
@[artikel "1:252" 3, artikel "1:253" 2, artikel "1:253b" 3, artikel "1:253b" 4, artikel "1:253b" 5, artikel "1:253c" 1, artikel "1:253c" 2, artikel "1:253c" 3, artikel "1:253c" 4,
  artikel "1:253d" 1, artikel "1:253d" 2, artikel "1:253d" 4, artikel "1:253g" 3, artikel "1:253g" 4, artikel "1:253h" 3, artikel "1:253q" 3, artikel "1:253q" 5, artikel "1:253t" 3, artikel "1:282" 3]
def Gezagsverzoek.toets : Gezagsverzoek → Gezagstoets
  | .moederNaOnbevoegdheid .andereOuder | .inPlaatsVan .andereOuder | .naOntbreken true => .alleenIndienWenselijk
  | .overlevendeOuder | .binnenJaarNaAangewezenVoogd | .bijOnbevoegdheidAnder | .weerBevoegd => .tenzijVerzet
  | .gezamenlijkZonderInstemming => .klemcriterium
  | _ => .tenzijVerwaarlozing

/-- **Tegen een voogd staat een ouder sterker dan tegen de andere ouder.** Bij dezelfde weging (niet wenselijk, geen verwaarlozing) neemt hij het gezag van een voogd over, niet dat van de andere ouder. -/
theorem art1_253c_voogdOfOuder (b : Belangenweging) (w : b.wenselijk = false) (v : b.vreesVerwaarlozing = false) :
    (Gezagsverzoek.inPlaatsVan .voogd).toets.toewijzen b = true ∧ (Gezagsverzoek.inPlaatsVan .andereOuder).toets.toewijzen b = false := by
  simp [Gezagsverzoek.toets, Gezagstoets.toewijzen, w, v]

/-- Art. 1:253d lid 3: vragen beide ouders het gezag ieder voor zich, dan krijgt degene het bij wie dat het meest in het belang van het kind is. -/
@[artikel "1:253d" 3]
def art1_253d_lid3_toegewezen (belangBijMoederGroter : Bool) : Gezagsdrager := if belangBijMoederGroter then .moeder else .andereOuder

/-- Art. 1:253c lid 5: ook de moeder zelf kan gezamenlijk gezag vragen. Art. 1:253e: wordt het gezag aan de een gegeven, dan verliest de ander het, behalve bij gezamenlijk gezag. -/
@[artikel "1:253c" 5, artikel "1:253e"]
def art1_253e_nieuwGezag (gezamenlijkToegewezen : Bool) (verzoeker : Gezagsdrager) : List Gezagsdrager := if gezamenlijkToegewezen then [.moeder, .andereOuder] else [verzoeker]

/-! ## Gezag na scheiding, hertrouwen en overlijden (art. 1:251a, 1:253, 1:253f–1:253h, 1:253n–1:253p) -/

/-- Art. 1:251a lid 1: na scheiding gaat het gezag alleen naar één ouder bij klem of verloren of als dat anderszins noodzakelijk is. -/
@[artikel "1:251a" 1, artikel "1:253n" 2]
def art1_251a_eenhoofdig (b : Belangenweging) : Bool := b.klem || b.noodzakelijkAlleen

/-- **Gezamenlijk gezag is aan beide kanten het uitgangspunt.** Het beëindigen na scheiding (art. 1:251a) en het weigeren van gezamenlijk gezag aan een ongehuwde ouder (art. 1:253c lid 2) vragen precies hetzelfde. -/
theorem art1_251a_zelfdeMaat (b : Belangenweging) : art1_251a_eenhoofdig b = !Gezagsverzoek.gezamenlijkZonderInstemming.toets.toewijzen b := by
  simp [art1_251a_eenhoofdig, Gezagsverzoek.toets, Gezagstoets.toewijzen]

/-- Hoe de rechter tot een beslissing over eenhoofdig gezag komt. -/
@[artikel "1:251a" 1, artikel "1:251a" 2, artikel "1:251a" 3, artikel "1:251a" 4]
inductive AanleidingGezag where
  /-- Lid 1 en 2: op verzoek van een of beide ouders, bij de scheiding of later. -/
  | ouder
  /-- Lid 3: aanvulling voor een vergeten kind, op verzoek van een ouder of de raad of ambtshalve. -/
  | aanvulling
  /-- Lid 4: het kind stelt er prijs op; twaalf jaar of ouder, of jonger en in staat zijn belangen te waarderen. -/
  | kind (leeftijd : Nat) (redelijkeWaardering : Bool)
  deriving DecidableEq, Repr

@[artikel "1:251a" 1, artikel "1:251a" 2, artikel "1:251a" 3, artikel "1:251a" 4]
def AanleidingGezag.kan : AanleidingGezag → Bool
  | .ouder | .aanvulling => true
  | .kind l r => decide (12 ≤ l) || r

/-- Art. 1:253 lid 1, 3 en 4: hertrouwen de ouders of verzoenen zij zich, dan herleeft het gezamenlijk gezag, tenzij een van hen onbevoegd is, zijn gezag is beëindigd of het met een ander dan een ouder wordt uitgeoefend. -/
@[artikel "1:253" 1, artikel "1:253" 3, artikel "1:253" 4]
def art1_253_herleeft (onbevoegd beeindigd metEenAnder : Bool) : Bool := !(onbevoegd || beeindigd || metEenAnder)

/-- Art. 1:253f en 1:253g lid 1 en 2 en 1:253x lid 1: wat er na de dood van een gezagsdrager gebeurt. -/
@[artikel "1:253f", artikel "1:253g" 1, artikel "1:253g" 2, artikel "1:253x" 1]
inductive NaOverlijden where
  /-- Art. 1:253f: de overlevende ouder die ook gezag had, houdt het van rechtswege alleen. -/
  | ouderHoudtGezag
  /-- Art. 1:253x lid 1: de ander wordt van rechtswege voogd. -/
  | anderWordtVoogd
  /-- Art. 1:253g: de rechter beslist, op verzoek van de raad of de ouder of ambtshalve. -/
  | rechterBeslist
  deriving DecidableEq, Repr

@[artikel "1:253f", artikel "1:253g" 1, artikel "1:253x" 1, artikel "1:253x" 3]
def naOverlijden (overlevendeOuderHadGezag anderHadGezag : Bool) : NaOverlijden :=
  if overlevendeOuderHadGezag then .ouderHoudtGezag else if anderHadGezag then .anderWordtVoogd else .rechterBeslist

/-- **Sterft een ouder die het gezag met zijn nieuwe partner deelde, dan gaat die partner voor de andere ouder.** Die ouder kan wel altijd alsnog gezag vragen (art. 1:253x lid 2), maar de soepele toets van art. 1:253g geldt dan niet (lid 3). -/
@[artikel "1:253x" 2, artikel "1:253x" 3]
theorem art1_253x_partnerVoor : naOverlijden false true = .anderWordtVoogd ∧ naOverlijden false false = .rechterBeslist := ⟨rfl, rfl⟩

/-- De grond om een beslissing over gezag te wijzigen: gewijzigde omstandigheden of onjuiste of onvolledige gegevens. Art. 1:253h lid 2, 1:253n lid 1, 1:253o en 1:253v lid 3 en 4 (alleen het eerste). -/
@[artikel "1:253h" 1, artikel "1:253h" 2, artikel "1:253n" 1, artikel "1:253n" 2, artikel "1:253o", artikel "1:277" 2]
def wijzigingsgrond (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool := omstandighedenGewijzigd || onjuisteGegevens

/-- Art. 1:253h lid 1 en 3: de overlevende ouder krijgt alsnog gezag naast een voogd. Was de voogd door de overledene aangewezen en is er nog geen jaar om, dan volstaat dat het belang van het kind zich niet verzet; anders is een
wijzigingsgrond nodig. -/
@[artikel "1:253h" 1, artikel "1:253h" 2, artikel "1:253h" 3]
def art1_253h_alsnog (aangewezenDoorOverledene : Bool) (voogdijBegonnen verzoek : Dag) (b : Belangenweging) (grond : Bool) : Bool :=
  if aangewezenDoorOverledene && decide (verzoek ≤ Kalender.jarenLater voogdijBegonnen 1) then Gezagsverzoek.binnenJaarNaAangewezenVoogd.toets.toewijzen b
  else grond && b.wenselijk

/-- Art. 1:253p, 1:253u, 1:253y, 1:280 onder b en 1:281: vanaf wanneer een beslissing over gezag of voogdij werkt: zodra zij in kracht van gewijsde is, of de dag na verstrekking of verzending als zij uitvoerbaar bij voorraad is. Art. 1:253p
lid 2: na een scheiding niet voor de inschrijving van de scheiding. -/
@[artikel "1:253p" 1, artikel "1:253p" 2, artikel "1:253u", artikel "1:253y" 1, artikel "1:253y" 2, artikel "1:280", artikel "1:281" 1, artikel "1:281" 2]
def gezagsingang (gewijsde : Dag) (voorraadVerzonden : Option Dag) (inschrijvingScheiding : Dag := 0) : Dag :=
  max ((voorraadVerzonden.map (· + 1)).getD gewijsde) inschrijvingScheiding

/-- Eenhoofdig gezag na scheiding begint nooit voordat de scheiding een feit is, hoe snel de beschikking ook uitvoerbaar is. -/
theorem art1_253p_nietVoorScheiding (g : Dag) (v : Option Dag) (i : Dag) : i ≤ gezagsingang g v i := Nat.le_max_right _ _

/-! ## Geschillen (art. 1:253a) -/

/-- Art. 1:253a lid 2: wat een regeling kan bevatten. -/
@[artikel "1:253a" 1, artikel "1:253a" 2, artikel "1:253a" 4]
inductive Gezagsregeling where
  | zorgverdeling
  /-- Met overeenkomstige toepassing van art. 1:377a lid 3. -/
  | tijdelijkContactverbod
  | hoofdverblijfplaats
  | informatieEnRaadpleging
  | informatieDoorDerden
  deriving DecidableEq, Repr

/-- Art. 1:253a lid 3: ontbreekt het verplichte ouderschapsplan, dan houdt de rechter het verzoek aan, tenzij het belang van het kind dat niet toelaat. Lid 5: eerst een vergelijk beproeven; komt dat er niet, dan kan een dwangmiddel. -/
@[artikel "1:253a" 3]
def art1_253a_aanhouden (planVerplicht planErIs belangKindVergtBeslissing : Bool) : Bool := planVerplicht && !planErIs && !belangKindVergtBeslissing

@[artikel "1:253a" 5]
def art1_253a_dwangmiddel (vergelijkBeproefd vergelijkBereikt belangKindVerzet : Bool) : Bool := vergelijkBeproefd && !vergelijkBereikt && !belangKindVerzet

/-- Art. 1:253a lid 6: de rechtbank behandelt het verzoek binnen zes weken. -/
@[artikel "1:253a" 6]
def art1_253a_behandelenVoor (verzoek : Dag) : Dag := verzoek + weken 6

vereist WetboekVanBurgerlijkeRechtsvordering art "812" voor art1_253a_dwangmiddel omdat "art. 1:253a lid 5: tenuitvoerlegging met de sterke arm"

/-! ## Meerderjarigverklaring (art. 1:253ha) -/

/-- Een verzoek van of voor een minderjarige moeder om haar meerderjarig te verklaren. -/
@[artikel "1:253ha" 1, artikel "1:253ha" 2, artikel "1:253ha" 3, artikel "1:253ha" 4]
structure Meerderjarigverklaring where
  vrouw : Bool := true
  geboren : Datum
  bevallen : Option Datum
  /-- Ingediend door de raad; dan is haar schriftelijke, niet ingetrokken toestemming nodig. -/
  doorRaad : Bool := false
  toestemming : Bool := true
  wilZelfVerzorgen : Bool := true
  /-- Lid 4: in het belang van moeder en kind. -/
  wenselijk : Bool
  deriving DecidableEq, Repr

/-- Art. 1:253ha: vanaf zestien jaar. Het verzoek kan al voor de bevalling, de beslissing niet eerder dan na de bevalling en na haar zestiende verjaardag. -/
@[artikel "1:253ha" 1, artikel "1:253ha" 2, artikel "1:253ha" 3, artikel "1:253ha" 4]
def Meerderjarigverklaring.kanOp (m : Meerderjarigverklaring) (op : Datum) : Bool :=
  m.vrouw && m.wilZelfVerzorgen && (!m.doorRaad || m.toestemming) && m.geboren.leeftijdBereikt op 16 && m.bevallen.any (fun b => decide (b.nr ≤ op.nr)) && m.wenselijk

/-- Lid 5: zij kan zelf procederen en in beroep gaan. -/
@[artikel "1:253ha" 5]
def art1_253ha_lid5_bekwaam (m : Meerderjarigverklaring) : Bool := m.vrouw

/-- **Een meisje van zestien kan door een rechterlijke verklaring gezag krijgen, een jongen van zeventien nooit.** De tekst zegt "de minderjarige vrouw". Na de verklaring is zij niet meer minderjarig (art. 1:233), dus ook niet meer onbevoegd (art. 1:246). -/
theorem art1_253ha_alleenVrouw :
    ({ geboren := ⟨2008, 1, 1⟩, bevallen := some ⟨2024, 2, 1⟩, wenselijk := true } : Meerderjarigverklaring).kanOp ⟨2024, 2, 9⟩ = true ∧
      (∀ op, ({ vrouw := false, geboren := ⟨2006, 12, 1⟩, bevallen := some ⟨2024, 2, 1⟩, wenselijk := true } : Meerderjarigverklaring).kanOp op = false) ∧
      art1_246_onbevoegd ⟨2008, 1, 1⟩ ⟨2024, 2, 9⟩ = true ∧ art1_246_onbevoegd ⟨2008, 1, 1⟩ ⟨2024, 2, 9⟩ (meerderjarigVerklaard := true) = false := by
  refine ⟨by decide +kernel, fun op => by simp [Meerderjarigverklaring.kanOp], by decide +kernel, by decide +kernel⟩

/-! ## Het bewind van de ouders (art. 1:253i–1:253m) -/

/-- Hoe het bewind over het vermogen van het kind is geregeld. -/
@[artikel "1:253i" 4]
inductive Bewindsafwijking where
  | geen
  /-- Onder a: de rechter gaf het gezag aan één ouder en het bewind aan de ander, op verzoek en zonder verzet. -/
  | ouderZonderGezag
  /-- Onder b: art. 1:276 lid 2, goederen van kinderen onder verschillend gezag. -/
  | gemeenschappelijkeGoederen
  /-- Onder c: de schenker of erflater wees een ander aan voor deze goederen. -/
  | schenkerOfErflater
  deriving DecidableEq, Repr

/-- Art. 1:253i lid 1 en 3: mag deze ouder alleen namens het kind handelen? Bij gezamenlijk gezag zolang van bezwaar van de ander niet is gebleken. Geschillen gaan naar de kantonrechter (lid 2). -/
@[artikel "1:253i" 1, artikel "1:253i" 2, artikel "1:253i" 3, artikel "1:253i" 4, artikel "1:253i" 6]
def art1_253i_magAlleen (aantalGezagsdragers : Nat) (bezwaarAnder : Bool) (afwijking : Bewindsafwijking) : Bool :=
  afwijking == .geen && (aantalGezagsdragers == 1 || !bezwaarAnder)

/-- Lid 5: bij een schenkings- of testamentair bewind kunnen de ouders met gezag rekening en verantwoording vragen. -/
@[artikel "1:253i" 5]
def art1_253i_rekeningVragen (afwijking : Bewindsafwijking) (heeftGezag : Bool) : Bool := afwijking == .schenkerOfErflater && heeftGezag

/-- Art. 1:253j: aansprakelijk voor schade door slecht bewind, niet voor de vruchten waarvan de ouder zelf het genot heeft. -/
@[artikel "1:253j"]
def art1_253j_schade (slechtBewind : Bool) (schade waarvanVruchten : Nat) (heeftVruchtgenot : Bool) : Nat :=
  if slechtBewind then schade - (if heeftVruchtgenot then waarvanVruchten else 0) else 0

/-- Art. 1:253k: de voogdijregels die ook voor het bewind van ouders gelden: art. 1:342 lid 2, 1:344–1:357 en 1:370. Zij staan in `BewindVoogd.lean`. -/
@[artikel "1:253k"]
def art1_253k_vanToepassing (artikelnummer : Nat) (lid : Nat := 0) : Bool :=
  (artikelnummer == 342 && lid == 2) || decide (344 ≤ artikelnummer && artikelnummer ≤ 357) || artikelnummer == 370

/-- Art. 1:253l lid 1 en 2 en 1:253m: het vruchtgenot van het vermogen van het kind. Ook een ouder wiens gezag is beëindigd houdt het, tenzij de andere ouder het gezag heeft; niet als schenker of erflater het uitsloot. -/
@[artikel "1:253l" 1, artikel "1:253l" 2, artikel "1:253m"]
def art1_253l_vruchtgenot (heeftGezag gezagBeeindigd andereOuderHeeftGezag uitgesloten : Bool) : Bool :=
  !uitgesloten && (heeftGezag || (gezagBeeindigd && !andereOuderHeeftGezag))

/-- **Wie het gezag door de rechter verliest, houdt de rente op het spaargeld van zijn kind als er een voogd komt; wie het na een scheiding verliest niet.** Lid 2 spreekt van gezag dat "is beëindigd". -/
theorem art1_253l_naBeeindiging : art1_253l_vruchtgenot false true false false = true ∧ art1_253l_vruchtgenot false true true false = false ∧
    art1_253l_vruchtgenot false false true false = false := by decide

/-- Lid 1, tweede zin: het inwonende kind met een vast inkomen uit arbeid draagt naar draagkracht bij aan het huishouden. -/
@[artikel "1:253l" 1]
def art1_253l_kindDraagtBij (inwonend inkomenUitArbeid incidenteel : Bool) : Bool := inwonend && inkomenUitArbeid && !incidenteel

/-- Lid 3: aan het vruchtgenot zijn de lasten verbonden die op een vruchtgebruiker rusten (art. 3:220): de ouder betaalt het gewone onderhoud, niet de grote reparatie. -/
@[artikel "1:253l" 3]
def art1_253l_lid3_voorOuder (l : Last) : Bool := l.voorVruchtgebruiker

/-! ## Onbevoegdheid, onmogelijkheid en verblijf bij anderen (art. 1:253q–1:253s) -/

/-- Wat er gebeurt als een gezagsdrager uitvalt. -/
@[artikel "1:253q" 1, artikel "1:253q" 2, artikel "1:253q" 3, artikel "1:253r" 1]
inductive Uitval where
  | anderAlleen
  /-- De rechtbank geeft het gezag aan de andere ouder. -/
  | andereOuderDoorRechter
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:253q lid 1–3: bij gezamenlijk gezag gaat de ander alleen door; vallen beiden uit, dan komt er een voogd; valt een alleenstaande gezagsdrager uit, dan gaat de andere ouder voor, tenzij het belang van het kind zich verzet.
Art. 1:253r lid 1: hetzelfde bij (tijdelijke) onmogelijkheid of een onbekende verblijfplaats. -/
@[artikel "1:253q" 1, artikel "1:253q" 2, artikel "1:253q" 3, artikel "1:253r" 1]
def art1_253q_gevolg (gezamenlijk beideVallenUit andereOuderEr : Bool) (b : Belangenweging) : Uitval :=
  if gezamenlijk then (if beideVallenUit then .voogd else .anderAlleen)
  else if andereOuderEr && Gezagsverzoek.bijOnbevoegdheidAnder.toets.toewijzen b then .andereOuderDoorRechter else .voogd

/-- Art. 1:253q lid 4: wie de rechtbank kan vragen; zij kan het ook ambtshalve. -/
@[artikel "1:253q" 4]
inductive UitvalVerzoeker where
  | ouder
  | bloedOfAanverwant
  | raad
  | gecertificeerdeInstelling
  | aanvaardeRechtspersoon
  | ambtshalve
  deriving DecidableEq, Repr

/-- Art. 1:253q lid 1 en 5 en 1:253r lid 2: hoe het gezag terugkomt. -/
@[artikel "1:253q" 1, artikel "1:253q" 5, artikel "1:253r" 2]
inductive Gezagsherstel where
  | vanRechtswege
  /-- Op verzoek, tenzij het belang van het kind zich verzet. -/
  | verzoekTenzijVerzet
  /-- Alleen als aan art. 1:277 lid 1 is voldaan, zoals na een beëindiging. -/
  | verzoekMetToetsVan277
  deriving DecidableEq, Repr

@[artikel "1:253q" 1, artikel "1:253q" 5, artikel "1:253r" 2]
def herstelNaUitval (onmogelijkheidOfVermissing anderNamGezagWaar : Bool) : Gezagsherstel :=
  if anderNamGezagWaar then .vanRechtswege else if onmogelijkheidOfVermissing then .verzoekMetToetsVan277 else .verzoekTenzijVerzet

/-- **Wie buiten zijn schuld het gezag niet kon uitoefenen, krijgt het moeilijker terug dan wie onbevoegd was.** Een alleenstaande ouder die lang in coma lag (art. 1:253r) moet aan dezelfde eisen voldoen als een ouder wiens gezag is beëindigd; na
curatele (art. 1:253q) volstaat dat het belang van het kind zich niet verzet. -/
theorem art1_253r_strenger : herstelNaUitval true false = .verzoekMetToetsVan277 ∧ herstelNaUitval false false = .verzoekTenzijVerzet := ⟨rfl, rfl⟩

/-- De termijn van een jaar verzorging in het gezin die pleegouders rechten geeft (art. 1:253s, 1:265i, 1:267, 1:275, 1:299a en 1:336a). -/
@[artikel "1:253s" 1, artikel "1:265i" 1, artikel "1:267" 1, artikel "1:299a" 1, artikel "1:336a" 1]
def pleegjaar (sinds op : Datum) : Bool := sinds.leeftijdBereikt op 1

/-- Art. 1:253s lid 1 en 2: na een jaar mogen de ouders het kind alleen weghalen met toestemming van de verzorgers of van de rechtbank. -/
@[artikel "1:253s" 1, artikel "1:253s" 2]
def art1_253s_magWeghalen (metInstemmingGeplaatst : Bool) (sinds op : Datum) (toestemmingVerzorgers toestemmingRechtbank : Bool) : Bool :=
  !(metInstemmingGeplaatst && pleegjaar sinds op) || toestemmingVerzorgers || toestemmingRechtbank

/-- Art. 1:253s lid 3: een afwijzing geldt hoogstens zes maanden, tenzij voor het einde een ondertoezichtstelling of beëindiging van het gezag is verzocht; dan tot het gewijsde daarop. -/
@[artikel "1:253s" 3]
def art1_253s_afwijzingTot (beschikking termijn : Dag) (maatregelGewijsde : Option Dag) : Dag :=
  maatregelGewijsde.getD (min termijn (Kalender.maandenLater beschikking 6))

/-! ## Gezag met een ander dan een ouder (art. 1:253t–1:253y) -/

/-- Een verzoek van een ouder en zijn partner of een ander om samen gezag te krijgen. -/
@[artikel "1:253t" 1, artikel "1:253t" 2, artikel "1:253t" 3, artikel "1:253t" 4]
structure GezagMetAnder where
  verzoek : Datum
  ouderHeeftGezagAlleen : Bool := true
  nauweBetrekking : Bool := true
  /-- Het kind heeft ook een andere (juridische) ouder. -/
  andereOuder : Bool
  samenZorgSinds : Option Datum := none
  alleenGezagSinds : Option Datum := none
  /-- Lid 4: een van de gevallen van art. 1:253q lid 1 of 1:253r. -/
  uitval : Bool := false
  rechtspersoon : Bool := false
  weging : Belangenweging
  deriving DecidableEq, Repr

/-- Art. 1:253t lid 1–4. Is er een andere ouder, dan een jaar samen gezorgd en drie jaar alleen gezag. -/
@[artikel "1:253t" 1, artikel "1:253t" 2, artikel "1:253t" 3, artikel "1:253t" 4]
def GezagMetAnder.toewijsbaar (g : GezagMetAnder) : Bool :=
  g.ouderHeeftGezagAlleen && g.nauweBetrekking && !g.uitval && !g.rechtspersoon &&
    (!g.andereOuder || (g.samenZorgSinds.any (·.leeftijdBereikt g.verzoek 1) && g.alleenGezagSinds.any (·.leeftijdBereikt g.verzoek 3))) &&
    Gezagsverzoek.metEenAnder.toets.toewijzen g.weging

/-- **Een kind kan nooit drie gezagsdragers hebben.** Delen de ouders het gezag, dan kan een stiefouder er niet bij, hoe lang hij ook meezorgt. -/
theorem art1_253t_nietDrie (g : GezagMetAnder) (h : g.ouderHeeftGezagAlleen = false) : g.toewijsbaar = false := by simp [GezagMetAnder.toewijsbaar, h]

/-- Art. 1:253t lid 5 en 1:282 lid 7: naamswijziging tegelijk met gezamenlijk gezag of gezamenlijke voogdij: niet als een kind van twaalf of ouder niet instemde, het hoofdverzoek faalt of het belang van het kind zich verzet. -/
@[artikel "1:253t" 5, artikel "1:282" 7]
def naamswijzigingBijGezag (leeftijdKind : Nat) (kindStemdeIn hoofdverzoekToegewezen belangVerzet : Bool) : Bool :=
  hoofdverzoekToegewezen && !belangVerzet && (decide (leeftijdKind < 12) || kindStemdeIn)

/-- Art. 1:253v lid 1–3, 5 en 6: wat voor de ouder en de ander samen ook geldt. -/
@[artikel "1:253v" 1, artikel "1:253v" 2]
def art1_253v_vanToepassing : List String :=
  ["1:246", "1:247", "1:249", "1:250", "1:253a", "1:253i", "1:253j", "1:253k", "1:253l", "1:253m", "1:253n", "1:253q lid 1", "1:253q lid 2", "1:253r", "1:253s"]

/-- Art. 1:253v lid 3, 5 en 6: eindigt het gezamenlijk gezag of dat van de ouder, dan krijgt de ander het niet alleen en komt er geen voogd voordat de ouder zonder gezag een kans kreeg om het te vragen. Lid 4: is de ander
voogd geworden, dan kan een ouder altijd bij gewijzigde omstandigheden terugkomen. -/
@[artikel "1:253v" 3, artikel "1:253v" 4, artikel "1:253v" 5, artikel "1:253v" 6]
def art1_253v_magBeslissen (andereOuderEr gelegenheidGeboden : Bool) : Bool := !andereOuderEr || gelegenheidGeboden

/-- Art. 1:253w: de laatste dag waarop de ander onderhoudsplichtig is na het einde van het gezamenlijk gezag: zo lang als het gezag duurde, of langer als de rechter dat bepaalt, maar nooit na de 21ste verjaardag van het kind. Eindigde het
gezag door de meerderjarigheid, dan tot 21. -/
@[artikel "1:253w"]
def art1_253w_onderhoudTot (gezagVanaf gezagTot : Dag) (kind21 : Dag) (doorMeerderjarigheid : Bool) (rechterTot : Option Dag := none) : Dag :=
  if doorMeerderjarigheid then kind21 else min kind21 (max (gezagTot + (gezagTot - gezagVanaf)) (rechterTot.getD 0))

/-- **Wie als stiefouder twee jaar gezag had, betaalt na de breuk nog twee jaar.** Een vader zonder gezag betaalt tot de 21ste verjaardag, ongeacht hoe lang hij meezorgde (art. 1:395a). -/
theorem art1_253w_spiegel (v d k : Nat) (h : v + 2 * d ≤ k) : art1_253w_onderhoudTot v (v + d) k false = v + 2 * d := by
  have hulp (k v d : Nat) (h : v + 2 * d ≤ k) : min k (max (v + d + (v + d - v)) 0) = v + 2 * d := by omega
  exact hulp k v d h

/-- De plicht eindigt nooit na de 21ste verjaardag. -/
theorem art1_253w_grens (v t k : Dag) (m : Bool) (r : Option Dag) : art1_253w_onderhoudTot v t k m r ≤ k := by
  unfold art1_253w_onderhoudTot; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

vereist Jeugdwet art "1.1" voor UitvalVerzoeker omdat "art. 1:253q lid 4: de gecertificeerde instelling"

end Wetgeving.BurgerlijkWetboek
