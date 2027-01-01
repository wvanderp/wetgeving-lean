import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangSchulden

/-!
# Burgerlijk Wetboek Boek 3, titel 7, afdeling 3: nietige en vernietigbare verdelingen (art. 3:195–3:200)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Naast de gewone gronden (`Vernietigingsgrond`) kent een verdeling een eigen grond: benadeling voor meer dan een kwart (art. 3:196). De termijnen wijken af van art. 3:52. Bovenaan staan twee regels uit afdeling 1 die met een ander boek rekenen: art. 3:179 lid 3 (schuldoverneming, Boek 6) en 3:181 lid 2 (bewind, Boek 1).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Schulden toedelen en het bewind van de onzijdige persoon (art. 3:179 lid 3 en 3:181 lid 2) -/

/-- Art. 3:179 lid 3 met art. 6:155 en 6:156: zijn de andere deelgenoten op dag `op` tegenover de schuldeiser bevrijd, als een schuld aan één van hen is toegedeeld? Dat is een schuldoverneming: zij werkt pas als de schuldeiser toestemt nadat partijen hem ervan kennis gaven, of met een toestemming vooraf en een schriftelijke kennisgeving. -/
@[artikel "3:179" 3]
def art3_179_anderenBevrijd (toedeling : Schuldoverneming) (op : Dag) : Bool := toedeling.werktVanaf.any (· ≤ op)

/-- **Neemt B bij de verdeling de lening over, dan kan de bank A blijven aanspreken tot zij heeft toegestemd.** Een toestemming van voor de kennisgeving telt niet, tenzij zij vooraf is gegeven volgens art. 6:156. -/
theorem art3_179_lening : let t : Schuldoverneming := { overeengekomenOp := 10, kennisgeving := some (20, true) }
    art3_179_anderenBevrijd t 1000 = false ∧ art3_179_anderenBevrijd { t with toestemmingOp := some 15 } 1000 = false ∧ art3_179_anderenBevrijd { t with toestemmingOp := some 30 } 30 = true ∧ art3_179_anderenBevrijd { t with toestemmingOp := some 30 } 29 = false ∧
    art3_179_anderenBevrijd { t with vooraf := some { op := 5 } } 20 = true := by decide

/-- Art. 3:181 lid 2: voert de onzijdige persoon het bewind? Hij moet in ontvangst nemen wat zijn vertegenwoordigde krijgt, en beheert het tot hij het afgeeft. -/
@[artikel "3:181" 2]
def art3_181_bewind (ontvangen afgegeven : Bool) : Bool := ontvangen && !afgegeven

/-- Art. 3:181 lid 2 met art. 1:410: geldt deze regel voor de voogd uit Boek 1 ook voor hem? Hij voert het bewind "op de voet van artikel 410 van Boek 1", zoals de bewindvoerder van een afwezige. -/
@[artikel "3:181" 2]
def art3_181_voogdregelGeldt (ontvangen afgegeven : Bool) (artikelnummer : Nat) (lid : Nat := 1) : Bool := art3_181_bewind ontvangen afgegeven && art1_410_vanToepassing artikelnummer lid

/-- **Wie voor de weigerende erfgenaam het geld in ontvangst neemt, beheert het zoals een bewindvoerder van een afwezige**: voor een belangrijke stap heeft hij de machtiging van art. 1:345 nodig. Het loon van art. 1:358 lid 3 krijgt hij niet; daarvoor is art. 3:181 lid 3. Na de afgifte is hij klaar. -/
theorem art3_181_ontvangst (n l : Nat) : art3_181_voogdregelGeldt true false 345 = true ∧ art3_181_voogdregelGeldt true false 358 = true ∧ art3_181_voogdregelGeldt true false 358 3 = false ∧ art3_181_voogdregelGeldt true true n l = false ∧ art3_181_voogdregelGeldt false false n l = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Niet iedereen deed mee (art. 3:195) -/

/-- Art. 3:195 lid 1: de geldigheid van een verdeling. `nodig`: wie moest meewerken (`Deelgenootschap.medewerkers`); `meegewerkt`: wie dat deed, zelf of vertegenwoordigd, ook door een onzijdig persoon (art. 3:181). -/
@[artikel "3:195" 1]
def art3_195_geldigheid (nodig meegewerkt : List Medewerker) (notarieel : Bool) : Geldigheid := if (weigeraars nodig meegewerkt).isEmpty then .geldig else if notarieel then .vernietigbaar else .nietig

/-- Art. 3:200: de vordering tot vernietiging vervalt drie jaar na de verdeling. Art. 3:195 lid 1: wie is overgeslagen heeft bovendien maar een jaar nadat hij ervan hoorde. Een vervaltermijn wordt niet gestuit of verlengd. Het jaar van art. 3:195 is een verjaring en kan wel worden gestuit (art. 3:316); hier is het zonder stuiting. "Door verloop van" telt zoals bij de verjaring (`termijnEinde`). -/
@[artikel "3:195" 1, artikel "3:200"]
def vernietigingVerdelingLaatsteDag (verdeling : Dag) (overgeslagenEnBekendSinds : Option Dag := none) : Dag :=
  let uiterst := termijnEinde verdeling 3
  overgeslagenEnBekendSinds.elim uiterst fun b => min uiterst (termijnEinde b 1)

/-- Art. 3:195 lid 1: kan deze persoon een notariële verdeling laten vernietigen omdat niet iedereen meedeed? "Slechts" met een vordering in rechte van iemand die zelf had moeten meedoen en dat niet deed, en op tijd. `bekend`: de dag waarop hij van de verdeling hoorde. -/
@[artikel "3:195" 1, artikel "3:200"]
def art3_195_kanVernietigen (nodig meegewerkt : List Medewerker) (notarieel : Bool) (eiser : Medewerker) (vordertInRechte : Bool) (verdeling : Dag) (bekend : Option Dag) (op : Dag) : Bool :=
  art3_195_geldigheid nodig meegewerkt notarieel == .vernietigbaar && (weigeraars nodig meegewerkt).contains eiser && vordertInRechte && decide (op ≤ vernietigingVerdelingLaatsteDag verdeling bekend)

/-- **De notaris redt een verdeling waarbij een erfgenaam is vergeten**: die is dan niet nietig, maar moet binnen een jaar worden aangevochten. Alleen de vergeten C kan dat, en alleen bij de rechter; B, die wel meedeed, kan er niet op terugkomen. Ook de vergeten bank met een hypotheek op een aandeel telt mee. -/
theorem art3_195_vergeten : let nodig := voorbeeldBoedel.medewerkers [] []; let mee : List Medewerker := [.deelgenoot "A", .deelgenoot "B"]; let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩; let kan := art3_195_kanVernietigen nodig mee; let v := dag 2024 1 1; let hoorde := some (dag 2024 6 1)
    art3_195_geldigheid nodig mee false = .nietig ∧ art3_195_geldigheid nodig mee true = .vernietigbaar ∧ art3_195_geldigheid nodig (.deelgenoot "C" :: mee) false = .geldig ∧ art3_195_geldigheid (voorbeeldBoedel.medewerkers ["bank"] []) nodig true = .vernietigbaar ∧
    kan true (.deelgenoot "C") true v hoorde (dag 2025 6 1) = true ∧ kan true (.deelgenoot "C") true v hoorde (dag 2025 6 2) = false ∧ kan true (.deelgenoot "C") true v none (dag 2025 6 2) = true ∧ kan true (.deelgenoot "B") true v hoorde (dag 2025 6 1) = false ∧ kan true (.deelgenoot "X") true v hoorde (dag 2025 6 1) = false ∧
    kan true (.deelgenoot "C") false v hoorde (dag 2025 6 1) = false ∧ kan false (.deelgenoot "C") true v hoorde (dag 2025 6 1) = false := by decide +kernel

/-- Het deel van een bedrag dat iemand toekomt; wie geen deelgenoot is, komt niets toe. -/
def Deelgenootschap.deelVan (g : Deelgenootschap) (bedrag : Nat) (naam : String) : Nat := ((g.deelgenoten.find? (·.naam == naam)).map (g.deel bedrag)).getD 0

/-- Art. 3:195 lid 2: wat ten behoeve van de gemeenschap van iemand kan worden teruggevorderd, omdat hij niet gerechtigd was of "voor een groter aandeel dan hem toekwam" opkwam. `verdeeldAls`: de deelgenoten en aandelen waarvan de verdeling uitging. Het gaat om het aandeel, niet om de goederen: wie meer goederen
krijgt en de overwaarde vergoedt (art. 3:185 lid 2 onder b), hoeft niets terug te geven. -/
@[artikel "3:195" 2]
def Deelgenootschap.terug (g verdeeldAls : Deelgenootschap) (waarde : Nat) (naam : String) : Nat := verdeeldAls.deelVan waarde naam - g.deelVan waarde naam

/-- **Deed er per ongeluk een niet-erfgenaam mee, dan geeft die alles terug en blijft de verdeling verder staan**, ook zonder notaris. Rekende A op de helft terwijl hij een derde had, dan geeft hij het verschil terug. Kwam hij voor zijn derde op, dan niets, ook niet als hij het hele huis kreeg en B en C uitbetaalde. -/
theorem art3_195_teVeel : let g := voorbeeldBoedel; let metX := { g with deelgenoten := { naam := "X" } :: g.deelgenoten }; let half : Deelgenootschap := { g with deelgenoten := [{ naam := "A", aandeel := 2 }, { naam := "B" }, { naam := "C" }] }; let nodig := g.medewerkers [] []
    g.terug metX 300000 "X" = 75000 ∧ g.terug half 300000 "A" = 50000 ∧ g.terug half 300000 "B" = 0 ∧ g.terug g 300000 "A" = 0 ∧ g.overbedeling 300000 300000 { naam := "A" } = 200000 ∧ art3_195_geldigheid nodig (.deelgenoot "X" :: nodig) false = .geldig := by decide

/-! ## Benadeling voor meer dan een kwart (art. 3:196 en 3:197) -/

/-- Een goed of schuld van de gemeenschap bij de verdeling (art. 3:196 lid 3). -/
@[artikel "3:196" 3]
structure Boedelpost where
  /-- De waarde "op het tijdstip van de verdeling", niet die van later. -/
  waardeBijVerdeling : Nat
  isSchuld : Bool := false
  /-- Onwaar als de post onverdeeld is gelaten; dan telt zij niet mee. -/
  verdeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:196 lid 3: waar een deelgenoot bij deze verdeling recht op had: zijn deel van de verdeelde goederen min de verdeelde schulden. Alleen bij een positief saldo: zijn er meer schulden dan goederen, dan geeft de regel 0, en wat "een vierde" van een negatief aandeel is, zegt de wet niet. -/
@[artikel "3:196" 3]
def Deelgenootschap.toekomendBijVerdeling (g : Deelgenootschap) (posten : List Boedelpost) (d : Deelgenoot) : Nat :=
  let som (schuld : Bool) := ((posten.filter fun p => p.verdeeld && p.isSchuld == schuld).map (·.waardeBijVerdeling)).sum
  g.deel (som false - som true) d

/-- Wat een deelgenoot kreeg en waar hij recht op had, naar de waarde op het tijdstip van de verdeling; onverdeelde goederen en schulden tellen niet mee (art. 3:196 lid 3, `Deelgenootschap.toekomendBijVerdeling`). -/
@[artikel "3:196" 1, artikel "3:196" 3, artikel "3:196" 4]
structure Toedeling where
  toekomend : Nat
  gekregen : Nat
  /-- Hij dwaalde over de waarde: `some false` als bewezen is dat hij die kende; `none` als niets is bewezen. -/
  gedwaald : Option Bool := none
  /-- Lid 4: hij aanvaardde de toedeling te zijnen bate of schade. -/
  teBateOfSchade : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:196 lid 1: voor meer dan een vierde benadeeld. -/
@[artikel "3:196" 1, artikel "3:196" 3]
def Toedeling.benadeeld (t : Toedeling) : Bool := decide (t.toekomend < 4 * (t.toekomend - t.gekregen))

/-- Art. 3:196: vernietigbaar wegens benadeling. Staat de benadeling vast, dan wordt dwaling vermoed (lid 2). -/
@[artikel "3:196" 1, artikel "3:196" 2, artikel "3:196" 4]
def Toedeling.vernietigbaar (t : Toedeling) : Bool := t.benadeeld && t.gedwaald.getD true && !t.teBateOfSchade

/-- **Precies een kwart te weinig is niet genoeg.** Wie € 75.000 krijgt in plaats van € 100.000 zit eraan vast; bij een euro minder niet. -/
theorem art3_196_grens : Toedeling.vernietigbaar { toekomend := 100000, gekregen := 75000 } = false ∧ Toedeling.vernietigbaar { toekomend := 100000, gekregen := 74999 } = true := by decide

/-- **Wie wist dat hij te weinig kreeg, of het voor lief nam, kan de verdeling niet wegens benadeling vernietigen.** Het gaat om dwaling, niet om de oneerlijke uitkomst. Andere gronden, zoals bedreiging, blijven wel bestaan (`Verdelingshandeling.vernietigbaar`). -/
theorem art3_196_wist (a b : Nat) (s : Bool) (w : Option Bool) : Toedeling.vernietigbaar { toekomend := a, gekregen := b, gedwaald := some false, teBateOfSchade := s } = false ∧ Toedeling.vernietigbaar { toekomend := a, gekregen := b, gedwaald := w, teBateOfSchade := true } = false := by simp [Toedeling.vernietigbaar]

/-- **Is een rekening van € 60.000 vergeten, dan telt die niet mee bij de vraag of iemand is benadeeld**: daarvoor is er een nadere verdeling (art. 3:179 lid 2). A had recht op een derde van € 90.000 na aftrek van de schuld en kreeg € 25.000: te weinig, maar geen kwart. Met de rekening erbij had het wel geleken. -/
theorem art3_196_vergetenRekening : let posten (rekeningVerdeeld : Bool) : List Boedelpost := [{ waardeBijVerdeling := 100000 }, { waardeBijVerdeling := 10000, isSchuld := true }, { waardeBijVerdeling := 60000, verdeeld := rekeningVerdeeld }, { waardeBijVerdeling := 9000, isSchuld := true, verdeeld := false }]
    let recht (b : Bool) := voorbeeldBoedel.toekomendBijVerdeling (posten b) { naam := "A" }
    recht false = 30000 ∧ recht true = 50000 ∧ Toedeling.vernietigbaar { toekomend := recht false, gekregen := 25000 } = false ∧ Toedeling.vernietigbaar { toekomend := recht true, gekregen := 25000 } = true := by decide

/-- Art. 3:197: wat de anderen moeten bijleggen, in geld of in natura, om vernietiging te voorkomen: alles wat aan het aandeel ontbrak. -/
@[artikel "3:197"]
def Toedeling.bijTeLeggen (t : Toedeling) : Nat := t.toekomend - t.gekregen

/-- Art. 3:197: is de verdeling nog wegens benadeling te vernietigen, als de anderen dit hebben bijgelegd? De bevoegdheid vervalt pas als het hele tekort is aangevuld. -/
@[artikel "3:197"]
def Toedeling.nogVernietigbaar (t : Toedeling) (bijgelegd : Nat) : Bool := t.vernietigbaar && decide (bijgelegd < t.bijTeLeggen)

/-- **Bijleggen tot net onder de grens van een kwart is niet genoeg**: art. 3:197 vraagt het hele tekort. Wie € 74.999 kreeg in plaats van € 100.000, kan nog vernietigen na € 1 en na € 25.000 erbij, maar niet na € 25.001. -/
theorem art3_197_heleTekort (u : Toedeling) (n : Nat) (h : u.bijTeLeggen ≤ n) : let t : Toedeling := { toekomend := 100000, gekregen := 74999 }
    t.nogVernietigbaar 0 = true ∧ t.nogVernietigbaar 1 = true ∧ t.nogVernietigbaar 25000 = true ∧ t.nogVernietigbaar 25001 = false ∧ Toedeling.nogVernietigbaar { t with gekregen := 75000 } 0 = false ∧ u.nogVernietigbaar n = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [Toedeling.nogVernietigbaar, Nat.not_lt.2 h]

/-! ## Termijnen en de rechter (art. 3:198–3:200) -/

/-- **Wie na drie jaar hoort dat hij is overgeslagen, is te laat.** Bij andere vernietigingsgronden begint de termijn pas als men het weet (art. 3:52), hier loopt hij door. Dat geldt alleen voor een notariële akte: zonder akte is de verdeling nietig, en daarvoor staat geen termijn. -/
theorem art3_200_teLaat (v b : Dag) : vernietigingVerdelingLaatsteDag v (some b) ≤ termijnEinde v 3 ∧ vernietigingVerdelingLaatsteDag v (some b) ≤ termijnEinde b 1 ∧ vernietigingVerdelingLaatsteDag v = termijnEinde v 3 := by
  refine ⟨?_, ?_, rfl⟩
  · simpa [vernietigingVerdelingLaatsteDag] using Nat.min_le_left _ _
  · simpa [vernietigingVerdelingLaatsteDag] using Nat.min_le_right _ _

/-- **Wie op 28 februari van de verdeling hoort, of haar die dag sluit, heeft in een schrikkeljaar tot en met 29 februari**, net als bij een andere vernietiging (art. 3:52). -/
theorem art3_200_schrikkeldag : let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩
    vernietigingVerdelingLaatsteDag (dag 2022 6 1) (some (dag 2023 2 28)) = dag 2024 2 29 ∧ vernietigingVerdelingLaatsteDag (dag 2021 2 28) = dag 2024 2 29 ∧
    (Vernietigingsgrond.bedrogDwalingOfBenadeling (some (dag 2021 2 28))).laatsteDag = some (vernietigingVerdelingLaatsteDag (dag 2021 2 28)) := by decide +kernel

/-- Vergelijk met bedrog bij een koop dat pas na vier jaar uitkomt: daar is nog drie jaar tijd. -/
theorem art3_200_tegenover52 : vernietigingVerdelingLaatsteDag (Datum.nr ⟨2020, 2, 1⟩) = Datum.nr ⟨2023, 2, 1⟩ ∧ vernietigingVerdelingLaatsteDag (Datum.nr ⟨2020, 2, 1⟩) < Datum.nr ⟨2024, 2, 9⟩ ∧
    (Vernietigingsgrond.bedrogDwalingOfBenadeling (some (Datum.nr ⟨2024, 2, 1⟩))).laatsteDag = some (Datum.nr ⟨2027, 2, 1⟩) := by decide +kernel

/-- Art. 3:198: in plaats van te vernietigen kan de rechter de verdeling wijzigen, als een partij dat verlangt. Art. 3:53 en 3:54 blijven gelden. -/
@[artikel "3:198"]
def art3_198_kanWijzigen (beroepInRechteOpVernietigbaarheid partijVerlangt : Bool) : Bool := beroepInRechteOpVernietigbaarheid && partijVerlangt

/-- **De rechter kan een scheve verdeling rechttrekken in plaats van haar over te doen, maar alleen als een partij dat wil.** -/
theorem art3_198_rechttrekken : art3_198_kanWijzigen true true = true ∧ art3_198_kanWijzigen true false = false ∧ art3_198_kanWijzigen false true = false := ⟨rfl, rfl, rfl⟩

/-- Gronden buiten dwaling over de waarde (art. 3:199): art. 6:228–6:230, de gewone dwaling, gelden voor een verdeling niet. -/
@[artikel "3:199"]
def art3_199_gewoneDwalingGeldt (isVerdeling : Bool) : Bool := !isVerdeling

/-- Art. 3:196 lid 1, 3:197 en 3:199: is een verdeling vernietigbaar? "Behalve op de algemene gronden" (`algemeneGrond`, zoals bedreiging of bedrog) ook wegens benadeling voor meer dan een vierde, zolang de anderen het tekort niet hebben bijgelegd; niet wegens een gewone dwaling. -/
@[artikel "3:196" 1, artikel "3:197", artikel "3:199"]
def Verdelingshandeling.vernietigbaar (v : Verdelingshandeling) (algemeneGrond gewoneDwaling : Bool) (t : Toedeling) (bijgelegd : Nat := 0) : Bool :=
  algemeneGrond || (gewoneDwaling && art3_199_gewoneDwalingGeldt v.isVerdeling) || (v.isVerdeling && t.nogVernietigbaar bijgelegd)

/-- **Dwalen over iets anders dan de waarde helpt bij een verdeling niet**, zoals over de staat van het dak, tenzij dat de waarde meer dan een kwart scheelt. Bij een gewone koop helpt het wel. Wie is bedreigd, kan altijd vernietigen, ook als hij wist dat hij te weinig kreeg. -/
theorem art3_199_dwaling (v : Verdelingshandeling) (h : v.isVerdeling = true) (d : Bool) (t : Toedeling) (n : Nat) : let koop : Verdelingshandeling := ⟨true, false, false, false⟩
    v.vernietigbaar false d t = t.nogVernietigbaar 0 ∧ v.vernietigbaar false true { toekomend := 100000, gekregen := 74999 } = true ∧ v.vernietigbaar false true { toekomend := 100000, gekregen := 75000 } = false ∧ v.vernietigbaar false true { toekomend := 100000, gekregen := 74999 } 25001 = false ∧
    koop.vernietigbaar false d t = d ∧ v.vernietigbaar true d t n = true := by
  refine ⟨by simp [Verdelingshandeling.vernietigbaar, art3_199_gewoneDwalingGeldt, h], ?_, ?_, ?_, by cases d <;> rfl, by simp [Verdelingshandeling.vernietigbaar]⟩ <;> simp [Verdelingshandeling.vernietigbaar, art3_199_gewoneDwalingGeldt, h] <;> decide

end Wetgeving.BurgerlijkWetboek
