import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorPersonen

/-!
# Burgerlijk Wetboek Boek 6: aansprakelijkheid voor zaken, opstallen en dieren (art. 6:173, 6:174, 6:179–6:181, 6:183 en 6:184)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

`Risicobron.vestigt` zegt of er aansprakelijkheid is en `Risicobron.wie` op wie zij rust. Gevaarlijke stoffen, stortplaatsen en mijnbouw staan in `GevaarlijkeStoffen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De bron van het gevaar (art. 6:173, 6:174 en 6:179) -/

/-- Een gebrek in een product volgens afdeling 3 van titel 3, voor zover art. 6:173 lid 2 daarnaar vraagt. -/
@[artikel "6:173" 2]
structure SamenloopProduct where
  /-- Onder a: aannemelijk is dat het gebrek niet bestond toen het product in de handel kwam, in gebruik werd gesteld of, bij een distributeur, op de markt werd aangeboden, of dat het na dat tijdstip ontstond. -/
  gebrekLaterOntstaan : Bool
  /-- Onder b: art. 6:185 lid 2 is van toepassing (de fabrikant heeft nog zeggenschap). -/
  zeggenschapFabrikant : Bool
  deriving DecidableEq, Repr

/-- Wat de schade veroorzaakte. In elk geval staat `ookBijKennis` voor de tenzij-clausule: de bezitter zou ook volgens art. 6:162 aansprakelijk zijn als hij het gevaar had gekend, of het gedrag van het dier in zijn macht had gehad. -/
@[artikel "6:173" 1, artikel "6:173" 2, artikel "6:173" 3, artikel "6:174" 1, artikel "6:179"]
inductive Risicobron where
  /-- Art. 6:173: een roerende zaak. `bijzonderGevaarBekend`: bekend is dat zo'n zaak bij een gebrek een bijzonder gevaar oplevert; `product`: het gebrek valt onder productaansprakelijkheid, voor schade als in die afdeling bedoeld. -/
  | roerendeZaak (schipOfLuchtvaartuig gebrekkig bijzonderGevaarBekend ookBijKennis : Bool) (product : Option SamenloopProduct := none)
  /-- Art. 6:174: een opstal. -/
  | opstal (gebrekkig gevaar ookBijKennis : Bool)
  /-- Art. 6:179: een dier. -/
  | dier (ookBijMacht : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:173, 6:174 lid 1 en 6:179: is er aansprakelijkheid als het gevaar zich verwezenlijkt? -/
@[artikel "6:173" 1, artikel "6:173" 2, artikel "6:173" 3, artikel "6:174" 1, artikel "6:179"]
def Risicobron.vestigt (r : Risicobron) (gevaarVerwezenlijkt : Bool) : Bool := gevaarVerwezenlijkt && match r with
  | .roerendeZaak s g b k p => !s && g && b && k && p.all fun p => p.gebrekLaterOntstaan && !p.zeggenschapFabrikant
  | .opstal g v k => g && v && k
  | .dier m => m

/-- **De eigenaar hoeft het gebrek niet te kennen.** Een dakpan die valt door een gebrek waar hij niets van wist, komt voor zijn rekening. Had hij het gevaar gekend en was hij dan nog niet aansprakelijk geweest, bijvoorbeeld omdat er geen tijd was iets te
doen, dan niet. -/
theorem art6_174_dakpan (k : Bool) : (Risicobron.opstal true true k).vestigt true = k ∧ (Risicobron.opstal false true true).vestigt true = false := by cases k <;> decide

/-- **Ontploft een telefoon door een fabricagefout, dan betaalt de fabrikant en niet de bezitter.** Pas als het gebrek later ontstond en de fabrikant er geen zeggenschap meer over had, is de bezitter aan zet. -/
theorem art6_173_lid2_telefoon (l z : Bool) : (Risicobron.roerendeZaak false true true true (some ⟨l, z⟩)).vestigt true = (l && !z) ∧ (Risicobron.roerendeZaak false true true true none).vestigt true = true ∧
    (Risicobron.roerendeZaak true true true true none).vestigt true = false := by cases l <;> cases z <;> decide

/-- **Een hond die uit eigen beweging bijt, komt voor rekening van de baas; een politiehond die op bevel terecht een dader vasthoudt niet.** Een gebrek is bij een dier niet nodig. -/
theorem art6_179_hond : (Risicobron.dier true).vestigt true = true ∧ (Risicobron.dier false).vestigt true = false := by decide

/-! ## Opstallen (art. 6:174 lid 2–6) -/

/-- Art. 6:174 lid 4: een opstal: een gebouw of werk dat duurzaam met de grond is verenigd, rechtstreeks of via een ander gebouw of werk. -/
@[artikel "6:174" 4]
def art6_174_lid4_opstal (o : Object) : Bool := o.gebouwOfWerk && (o.duurzaamRechtstreeksVerenigd || o.duurzaamViaAnderGebouwOfWerk)

/-- **Elke opstal is onroerend, maar niet elke onroerende zaak is een opstal.** Een boom en de grond zelf vallen onder art. 6:162; een losse kraam is een roerende zaak. -/
theorem art6_174_opstalOnroerend (o : Object) (h : art3_2_zaak o = true) (ho : art6_174_lid4_opstal o = true) : art3_3_onroerend o = true ∧ art6_174_lid4_opstal voorbeeldPerceel = false ∧ art3_3_onroerend voorbeeldPerceel = true ∧
    art6_174_lid4_opstal voorbeeldKraam = false := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp only [art6_174_lid4_opstal] at ho
  simp [art3_3_onroerend, h, ho]

/-- Een onderdeel van de openbare weg (art. 6:174 lid 6). -/
@[artikel "6:174" 6]
inductive Wegonderdeel where
  | rijbaan | weglichaam | weguitrusting
  /-- Iets naast of op de weg dat er niet bij hoort, zoals olie of een afgewaaide tak. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:174 lid 6: "mede" het weglichaam en de weguitrusting. -/
@[artikel "6:174" 6]
def Wegonderdeel.openbareWeg : Wegonderdeel → Bool
  | .ander => false
  | _ => true

/-- Wat voor opstal het is, voor de vraag wie aansprakelijk is (art. 6:174 lid 1–3). -/
@[artikel "6:174" 1, artikel "6:174" 2, artikel "6:174" 3]
inductive Opstalsoort where
  | gewoon
  | erfpacht
  | openbareWegOfWaterstaatswerk
  /-- `voorDitGebouw`: de kabel of leiding zit in een gebouw of werk en strekt tot toevoer of afvoer daarvoor. De uitzondering geldt "voor zover": dient een leiding in een flat ook het buurpand, dan telt voor welke van de twee functies de schade ontstond.
  `erfpacht`: het gebouw staat op grond in erfpacht. -/
  | kabelOfLeiding (voorDitGebouw erfpacht : Bool)
  /-- `inBedrijfGebruikt`: iemand gebruikt of gebruikte het werk in de uitoefening van zijn bedrijf. `erfpacht`: het ligt in grond in erfpacht. -/
  | ondergrondsWerk (inBedrijfGebruikt erfpacht : Bool)
  deriving DecidableEq, Repr

/-- Op wie een risicoaansprakelijkheid rust. -/
@[artikel "6:173" 1, artikel "6:174" 1, artikel "6:174" 2, artikel "6:174" 3, artikel "6:180" 2, artikel "6:181" 1, artikel "6:181" 2, artikel "6:183" 2]
inductive Risicodrager where
  | bezitter
  /-- De bezitter van het erfpachtsrecht. -/
  | erfpachter
  /-- Het overheidslichaam dat voor de goede staat moet zorgen. -/
  | overheidslichaam
  | leidingbeheerder
  /-- Wie het ondergrondse werk in zijn bedrijf gebruikt, volgens lid 3. -/
  | gebruikerOndergronds
  /-- Art. 6:180 lid 2: de verkrijger onder eigendomsvoorbehoud. -/
  | verkrijger
  /-- Art. 6:181: wie de zaak in zijn bedrijf gebruikt. -/
  | bedrijf
  /-- Art. 6:181 lid 2: het bedrijf waaraan de zaak ter beschikking is gesteld. -/
  | bedrijfDatGebruikt
  /-- Art. 6:183 lid 2: wie het gezag of de voogdij over de bezitter uitoefent. -/
  | gezagsdrager
  deriving DecidableEq, Repr

/-- Art. 6:174 lid 1–3. Een kabel of leiding voor het gebouw zelf valt terug op lid 1 en de eerste zin van lid 2: de bezitter, of bij erfpacht de erfpachter. Leeskeuze: een ondergronds werk dat nooit in een bedrijf is gebruikt, zoals een particuliere olietank, heeft geen
gebruiker als in lid 3; dan gelden lid 1 en de eerste zin van lid 2. -/
@[artikel "6:174" 1, artikel "6:174" 2, artikel "6:174" 3]
def Opstalsoort.drager : Opstalsoort → Risicodrager
  | .gewoon => .bezitter
  | .erfpacht => .erfpachter
  | .openbareWegOfWaterstaatswerk => .overheidslichaam
  | .kabelOfLeiding gebouw inErfpacht => if !gebouw then .leidingbeheerder else if inErfpacht then .erfpachter else .bezitter
  | .ondergrondsWerk bedrijf inErfpacht => if bedrijf then .gebruikerOndergronds else if inErfpacht then .erfpachter else .bezitter

/-- **Een leiding in huis hoort bij het huis, een tank in de tuin bij de tuin.** Is de grond in erfpacht, dan is voor allebei de erfpachter aansprakelijk; heeft een bedrijf de tank in gebruik, dan dat bedrijf. -/
theorem art6_174_leidingEnTank (e : Bool) : (Opstalsoort.kabelOfLeiding true true).drager = .erfpachter ∧ (Opstalsoort.kabelOfLeiding true false).drager = .bezitter ∧ (Opstalsoort.kabelOfLeiding false e).drager = .leidingbeheerder ∧
    (Opstalsoort.ondergrondsWerk true e).drager = .gebruikerOndergronds ∧ (Opstalsoort.ondergrondsWerk false false).drager = .bezitter ∧ (Opstalsoort.ondergrondsWerk false true).drager = .erfpachter := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wie een werk, stortplaats of mijn in welke periode gebruikte of exploiteerde; op volgorde, de eerste vooraan. Een periode duurt tot de volgende begint. `wie`: allen die het in die periode tegelijk deden, al of niet samen (art. 6:182). Komt er iemand bij, dan begint een nieuwe periode met allebei. -/
@[artikel "6:174" 3, artikel "6:176" 3, artikel "6:177" 4]
structure Gebruiksperiode where
  wie : List String
  vanaf : Dag
  deriving DecidableEq, Repr

/-- Art. 6:174 lid 3 (en 6:176 lid 3 en 4 en 6:177 lid 3 en 4): wie op dag `d` de gebruikers of exploitanten waren, of, als het gebruik toen al was beëindigd, de laatste. Wie later begint, wordt voor deze schade niet aansprakelijk. -/
@[artikel "6:174" 3, artikel "6:176" 3, artikel "6:177" 3, artikel "6:177" 4]
def gebruikerOp (perioden : List Gebruiksperiode) (d : Dag) : List String := (perioden.filter (·.vanaf ≤ d)).getLast?.elim [] (·.wie)

/-- **Wie een lekkende tank overneemt nadat de schade bekend werd, betaalt die niet**; wie haar daarvoor overnam wel, ook als het lek van zijn voorganger is. -/
theorem art6_174_lid3_overname : let l : List Gebruiksperiode := [⟨["oud"], 100⟩, ⟨["nieuw"], 200⟩]
    gebruikerOp l 199 = ["oud"] ∧ gebruikerOp l 200 = ["nieuw"] ∧ gebruikerOp l 9999 = ["nieuw"] ∧ gebruikerOp l 50 = [] := by decide

/-- Art. 6:174 lid 5: wie in de openbare registers als eigenaar van de opstal of de grond staat, wordt vermoed de bezitter te zijn, tot het tegendeel blijkt. -/
@[artikel "6:174" 5]
def art6_174_lid5_bezitter (ingeschrevenEigenaar : Bool) (bewezenBezitter : Option Bool) : Bool := bewezenBezitter.getD ingeschrevenEigenaar

/-- **De benadeelde hoeft niet verder te zoeken dan het kadaster.** Verkocht de eigenaar het huis zonder levering in te schrijven, dan moet hij zelf aantonen dat een ander bezit. -/
theorem art6_174_lid5_kadaster : art6_174_lid5_bezitter true none = true ∧ art6_174_lid5_bezitter true (some false) = false ∧ art6_174_lid5_bezitter false none = false ∧ Wegonderdeel.weguitrusting.openbareWeg = true ∧ Wegonderdeel.ander.openbareWeg = false := by decide

/-! ## Wie betaalt (art. 6:180, 6:181 en 6:183) -/

/-- Hoe de zaak, de opstal of het dier werd gehouden. -/
@[artikel "6:180" 2, artikel "6:181" 1, artikel "6:181" 2, artikel "6:183" 2]
structure Gebruik where
  /-- Art. 6:181 lid 1: in de uitoefening van een bedrijf gebruikt. -/
  inBedrijf : Bool := false
  /-- Art. 6:181 lid 1: het ontstaan van de schade staat met de uitoefening van het bedrijf in verband (telt alleen bij een opstal). -/
  verbandMetBedrijf : Bool := true
  /-- Art. 6:181 lid 2: het bedrijf stelde de zaak ter beschikking voor gebruik in het bedrijf van een ander, zoals bij verhuur. -/
  aanAnderBedrijf : Bool := false
  /-- Art. 6:180 lid 2: overgedragen onder opschortende voorwaarde van een tegenprestatie. -/
  eigendomsvoorbehoud : Bool := false
  /-- Art. 6:183 lid 2: de bezitter is een kind van nog geen veertien jaar. -/
  bezitterJongerDanVeertien : Bool := false
  /-- Art. 6:183 lid 2: de verkrijger onder eigendomsvoorbehoud is een kind van nog geen veertien jaar. -/
  verkrijgerJongerDanVeertien : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:173–6:183: op wie de aansprakelijkheid rust. Een bedrijf gaat voor de bezitter; voor wegen, leidingen en ondergrondse werken geldt dat niet, omdat art. 6:181 alleen art. 6:174 lid 1 en lid 2, eerste zin, noemt. Het gezag telt alleen bij
roerende zaken en dieren, en komt "in de plaats" van het kind op wie de aansprakelijkheid anders rust: de bezitter, of bij eigendomsvoorbehoud de verkrijger. -/
@[artikel "6:174" 2, artikel "6:180" 2, artikel "6:181" 1, artikel "6:181" 2, artikel "6:183" 2]
def Risicobron.wie (r : Risicobron) (soort : Opstalsoort) (g : Gebruik) : Risicodrager :=
  let (basis, isOpstal) : Risicodrager × Bool := match r with
    | .opstal _ _ _ => (soort.drager, true)
    | _ => (.bezitter, false)
  if basis != .bezitter && basis != .erfpachter then basis
  else if g.inBedrijf && (!isOpstal || g.verbandMetBedrijf) then (if g.aanAnderBedrijf then .bedrijfDatGebruikt else .bedrijf)
  else if basis == .bezitter && g.eigendomsvoorbehoud then (if !isOpstal && g.verkrijgerJongerDanVeertien then .gezagsdrager else .verkrijger)
  else if !isOpstal && g.bezitterJongerDanVeertien then .gezagsdrager
  else basis

/-- **Het paard van de manege is voor de manege, ook als het van een ander is.** Verhuurt de manege het paard aan een ander bedrijf, dan is het voor dat bedrijf. -/
theorem art6_181_manege (m : Bool) (s : Opstalsoort) : (Risicobron.dier m).wie s { inBedrijf := true } = .bedrijf ∧ (Risicobron.dier m).wie s { inBedrijf := true, aanAnderBedrijf := true } = .bedrijfDatGebruikt ∧ (Risicobron.dier m).wie s {} = .bezitter := ⟨rfl, rfl, rfl⟩

/-- **Valt er een dakpan van een winkelpand, dan betaalt de verhuurder als dat niets met de winkel te maken heeft.** Bij een losse zaak of een dier maakt dat verband niet uit. -/
theorem art6_181_winkelpand (a b c m : Bool) : (Risicobron.opstal a b c).wie .gewoon { inBedrijf := true, verbandMetBedrijf := false } = .bezitter ∧ (Risicobron.opstal a b c).wie .gewoon { inBedrijf := true } = .bedrijf ∧
    (Risicobron.dier m).wie .gewoon { inBedrijf := true, verbandMetBedrijf := false } = .bedrijf := ⟨rfl, rfl, rfl⟩

/-- **Voor een gat in de weg is altijd de wegbeheerder aan te spreken**, ook als een bedrijf de weg voor zijn werk gebruikt. -/
theorem art6_174_wegbeheerder (a b c : Bool) (g : Gebruik) : (Risicobron.opstal a b c).wie .openbareWegOfWaterstaatswerk g = .overheidslichaam ∧ (Risicobron.opstal a b c).wie (.kabelOfLeiding false false) g = .leidingbeheerder := ⟨rfl, rfl⟩

/-- **De hond van een kind van tien is voor rekening van de ouders, het huis dat het erfde niet**: art. 6:183 lid 2 noemt art. 6:174 niet, en op zijn leeftijd kan het kind zich niet beroepen (lid 1). -/
theorem art6_183_kind (m a b c : Bool) : (Risicobron.dier m).wie .gewoon { bezitterJongerDanVeertien := true } = .gezagsdrager ∧ (Risicobron.opstal a b c).wie .gewoon { bezitterJongerDanVeertien := true } = .bezitter := ⟨rfl, rfl⟩

/-- **Koopt een kind van dertien een hond op afbetaling, dan zijn de ouders aansprakelijk; verkoopt een kind er een, dan de volwassen koper.** Bij een opstal treedt het gezag niet in de plaats. -/
theorem art6_183_koopOpAfbetaling (m a b c k : Bool) (s : Opstalsoort) : (Risicobron.dier m).wie s { eigendomsvoorbehoud := true, bezitterJongerDanVeertien := k, verkrijgerJongerDanVeertien := true } = .gezagsdrager ∧
    (Risicobron.dier m).wie s { eigendomsvoorbehoud := true, bezitterJongerDanVeertien := k } = .verkrijger ∧ (Risicobron.opstal a b c).wie .gewoon { eigendomsvoorbehoud := true, verkrijgerJongerDanVeertien := k } = .verkrijger ∧
    (Risicobron.dier m).wie s { inBedrijf := true, eigendomsvoorbehoud := true, verkrijgerJongerDanVeertien := k } = .bedrijf := ⟨rfl, rfl, rfl, rfl⟩

/-- Een verweer dat de aangesprokene voert (art. 6:183 lid 1). -/
@[artikel "6:183" 1]
inductive PersoonlijkVerweer where
  | jeugdigeLeeftijd | geestelijkeOfLichamelijkeTekortkoming
  deriving DecidableEq, Repr

/-- Art. 6:183 lid 1: helpt dit verweer? `opGrondVanAfdeling2`: de aansprakelijkheid berust op art. 6:169–6:184. Bij eigen gedrag (art. 6:162) helpt de leeftijd volgens art. 6:164, en de tekortkoming alleen als de gedraging juist daardoor niet is toe te rekenen: zonder haar was dat wel zo geweest. -/
@[artikel "6:183" 1]
def PersoonlijkVerweer.helpt (v : PersoonlijkVerweer) (opGrondVanAfdeling2 : Bool) (d : Dader) (op : Datum) : Bool := !opGrondVanAfdeling2 && match v with
  | .jeugdigeLeeftijd => !d.geboren.leeftijdBereikt op 14
  | .geestelijkeOfLichamelijkeTekortkoming => !d.toerekenbaarLosVanLeeftijd && ({ d with tekortkoming := false } : Dader).toerekenbaarLosVanLeeftijd

/-- **Voor wat je doet ben je onder de veertien niet aansprakelijk, voor wat je bezit wel.** -/
theorem art6_183_lid1_bezit (v : PersoonlijkVerweer) (d : Dader) (op : Datum) (h : d.geboren.leeftijdBereikt op 14 = false) : v.helpt true d op = false ∧ PersoonlijkVerweer.jeugdigeLeeftijd.helpt false d op = true := by
  simp [PersoonlijkVerweer.helpt, h]

/-- Art. 6:180 lid 1 en 6:182: medebezitters (art. 6:173, 6:174 en 6:179) en gelijktijdige exploitanten (art. 6:176 en 6:177), ook als zij niet samenwerken, zijn hoofdelijk aansprakelijk. -/
@[artikel "6:180" 1, artikel "6:182"]
def art6_180_en_182_verdeling (aantal : Nat) : Option VerdelingAansprakelijkheid := art6_102_verdeling aantal true

/-- **De benadeelde kan bij één van de twee eigenaren van de hond de hele schade halen.** Zonder deze regel zou ieder voor een gelijk deel gebonden zijn (art. 6:6). -/
theorem art6_180_hond (s : Nat) : (art6_180_en_182_verdeling 2).map (·.teVorderen s 2) = some (s, 1) ∧ (art6_6_verdeling false none none false).teVorderen s 2 = (s, 2) := by
  simp [art6_180_en_182_verdeling, art6_102_verdeling, VerdelingAansprakelijkheid.teVorderen, art6_6_verdeling]

/-! ## Kosten van voorkomen (art. 6:184) -/

/-- Een maatregel om schade te voorkomen of te beperken (art. 6:184). -/
@[artikel "6:184" 1, artikel "6:184" 2]
structure Voorkomingsmaatregel where
  redelijk : Bool
  /-- Genomen na een ernstige en onmiddellijke dreiging van schade die volgens art. 6:173–6:182 moet worden vergoed. -/
  naErnstigeDreiging : Bool
  kosten : Nat
  /-- Lid 1 onder b: schade en verlies door de maatregel zelf. -/
  schadeDoorMaatregel : Nat := 0
  /-- Lid 2: een ander dan de bedreigde nam haar. Dan: het bedrag dat de bedreigde zelf had kunnen vorderen, na elk verweer tegen hem. -/
  bedreigdeHadKunnenVorderen : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 6:184: wat de aansprakelijke voor de maatregel moet vergoeden. De eis van redelijkheid staat alleen bij de kosten; de schade van onder b komt van "zulke maatregelen". -/
@[artikel "6:184" 1, artikel "6:184" 2]
def Voorkomingsmaatregel.vergoeding (m : Voorkomingsmaatregel) : Nat :=
  let bedrag := if m.redelijk && m.naErnstigeDreiging then m.kosten + m.schadeDoorMaatregel else 0
  m.bedreigdeHadKunnenVorderen.elim bedrag (min bedrag)

/-- **De buurman die een brandende gastank blust, krijgt zijn kosten vergoed, maar niet meer dan de bedreigde zelf had kunnen vragen.** Zonder ernstige dreiging blijft alleen art. 6:96 lid 2 onder a over. -/
theorem art6_184_blussen (k s g : Nat) : (Voorkomingsmaatregel.mk true true k s none).vergoeding = k + s ∧ (Voorkomingsmaatregel.mk true true k s (some g)).vergoeding ≤ g ∧ (Voorkomingsmaatregel.mk true false k s none).vergoeding = 0 ∧
    (Schadepost.voorkoming true).komtInAanmerking false = true := by
  refine ⟨by simp [Voorkomingsmaatregel.vergoeding], ?_, by simp [Voorkomingsmaatregel.vergoeding], rfl⟩
  simp only [Voorkomingsmaatregel.vergoeding, Option.elim]; exact Nat.min_le_right _ _

/-- **Een geestelijke tekortkoming helpt alleen bij een nalaten**, en alleen bij aansprakelijkheid voor eigen gedrag. Wie zonder tekortkoming ook geen schuld heeft, wint niet met dit verweer maar doordat de schuld ontbreekt. -/
theorem art6_183_tekortkoming (d : Dader) (o : Datum) : let v := PersoonlijkVerweer.geestelijkeOfLichamelijkeTekortkoming
    v.helpt false { d with doen := true } o = false ∧ v.helpt false { d with schuld := false } o = false ∧ v.helpt false { d with tekortkoming := false } o = false ∧ v.helpt true d o = false ∧
    v.helpt false { d with doen := false, tekortkoming := true, neemtSchuldWeg := true, schuld := true, voorZijnRekening := false } o = true := by
  obtain ⟨g, s, r, h, t, n⟩ := d
  cases s <;> cases r <;> cases h <;> cases t <;> cases n <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
