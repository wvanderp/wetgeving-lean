import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 6: rechtsgevolgen van overeenkomsten (art. 6:248–6:260)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Wat een contract tussen partijen doet, wie er later ook aan gebonden is (rechtsopvolgers, kopers, derden) en wanneer de rechter het kan wijzigen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Aanvullen en beperken (art. 6:248) -/

/-- Waar een rechtsgevolg uit voortvloeit (art. 6:248 lid 1). -/
@[artikel "6:248" 1]
inductive Gevolgbron where
  | overeengekomen
  | wet | gewoonte | redelijkheidEnBillijkheid
  deriving DecidableEq, Repr

/-- Een regel tussen partijen. -/
@[artikel "6:248" 1, artikel "6:248" 2]
structure Contractregel where
  bron : Gevolgbron
  /-- Lid 1: hij vloeit naar de aard van de overeenkomst daaruit voort. Voor wat is overeengekomen niet nodig. -/
  volgtNaarAard : Bool := true
  /-- Lid 2: toepassing is in de gegeven omstandigheden naar redelijkheid en billijkheid onaanvaardbaar (oordeel). -/
  onaanvaardbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:248: geldt de regel tussen partijen? Lid 2 is voor contracten wat art. 6:2 lid 2 voor elke verbintenis is. -/
@[artikel "6:248" 1, artikel "6:248" 2]
def Contractregel.geldt (r : Contractregel) : Bool := art6_2_regelGeldt (r.bron == .overeengekomen || r.volgtNaarAard) true r.onaanvaardbaar

/-- **Afspraak is afspraak, maar niet altijd.** Ook wat zwart op wit staat, geldt niet als het beroep erop onaanvaardbaar is; en wat er niet in staat, kan toch gelden. -/
theorem art6_248_afspraak : (Contractregel.mk .overeengekomen false false).geldt = true ∧ (Contractregel.mk .overeengekomen true true).geldt = false ∧ (Contractregel.mk .redelijkheidEnBillijkheid true false).geldt = true ∧ (Contractregel.mk .gewoonte false false).geldt = false := by decide

/-! ## Rechtsopvolgers onder algemene titel en afwijken (art. 6:249 en 6:250) -/

/-- Art. 6:249: gelden de gevolgen ook voor de rechtsopvolger? Onder algemene titel wel, maar niet voor een kind bij een wettelijke verdeling (art. 4:13), en steeds tenzij uit het contract iets anders volgt. -/
@[artikel "6:249"]
def art6_249_opvolgerGebonden (wijze : Verkrijgingswijze) (kindBijWettelijkeVerdeling : Bool) (contractAnders : Option Bool := none) : Bool := contractAnders.getD (wijze.algemeneTitel && !kindBijWettelijkeVerdeling)

/-- **Een erfgenaam erft ook de contracten, een koper niet.** Laat een vader een vrouw en een kind na, dan is volgens de wettelijke verdeling alleen zij gebonden; zonder echtgenote wel het kind. -/
theorem art6_249_erfgenaam (n : Nat) : art6_249_opvolgerGebonden .erfopvolging (art4_13_vanToepassing true .geregistreerd (n + 1) false) = false ∧ art6_249_opvolgerGebonden .erfopvolging (art4_13_vanToepassing false .geregistreerd (n + 1) false) = true ∧
    art6_249_opvolgerGebonden .overdracht false = false := by
  have h : Relatie.geregistreerd.echtgenootInTitel3 = true := rfl
  simp [art6_249_opvolgerGebonden, art4_13_vanToepassing, h, Verkrijgingswijze.algemeneTitel]

/-- Art. 6:250: kunnen partijen van deze bepaling van art. 6:251–6:260 afwijken? Bij art. 6:252 lid 2 is alleen de eis van een notariële akte dwingend. -/
@[artikel "6:250"]
def art6_250_afwijkenMag (artikel lid : Nat) (overNotarieleAkte : Bool := false) : Bool :=
  decide (251 ≤ artikel) && decide (artikel ≤ 260) && !([257, 258, 259, 260].contains artikel || [(251, 3), (252, 3), (253, 1)].contains (artikel, lid) || ((artikel, lid) == (252, 2) && overNotarieleAkte))

/-- **"Partijen sluiten een beroep op onvoorziene omstandigheden uit" werkt niet.** Afspreken dat een derdenbeding niet kan worden herroepen, mag wel. -/
theorem art6_250_onvoorzien : art6_250_afwijkenMag 258 1 = false ∧ art6_250_afwijkenMag 253 2 = true ∧ art6_250_afwijkenMag 253 1 = false ∧ art6_250_afwijkenMag 252 2 true = false ∧ art6_250_afwijkenMag 252 2 = true := by decide

/-! ## Rechten die met een goed meegaan (art. 6:251) -/

/-- Een recht uit een contract dat met een goed samenhangt (art. 6:251). -/
@[artikel "6:251" 1, artikel "6:251" 3, artikel "6:251" 4]
structure KwalitatiefRecht where
  vatbaarVoorOvergang : Bool := true
  /-- De schuldeiser heeft er alleen belang bij zolang hij het goed houdt. -/
  alleenBelangMetGoed : Bool := true
  /-- Lid 3: de verkrijger verklaart aan de wederpartij dat hij het recht niet aanvaardt. -/
  verkrijgerWeigert : Bool := false
  /-- Lid 4: uit de overdracht volgt dat het niet overgaat. -/
  uitgeslotenBijOverdracht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:251 lid 1, 3 en 4: gaat het recht over op wie het goed onder bijzondere titel krijgt? -/
@[artikel "6:251" 1, artikel "6:251" 3, artikel "6:251" 4]
def KwalitatiefRecht.gaatOver (r : KwalitatiefRecht) (wijze : Verkrijgingswijze) : Bool := !wijze.algemeneTitel && r.vatbaarVoorOvergang && r.alleenBelangMetGoed && !r.verkrijgerWeigert && !r.uitgeslotenBijOverdracht

/-- De tegenprestatie voor het recht: bedragen voor de tijd voor en na de overgang (art. 6:251 lid 2). -/
@[artikel "6:251" 2]
def KwalitatiefRecht.verkrijgerBetaalt (r : KwalitatiefRecht) (wijze : Verkrijgingswijze) (_voor na : Nat) : Nat := if r.gaatOver wijze then na else 0

/-- Art. 6:251 lid 2: blijft de vervreemder naast de verkrijger aansprakelijk? Niet voor zover de wederpartij na de overgang bij wanbetaling van haar verbintenis af kan, door ontbinding of beëindiging. -/
@[artikel "6:251" 2]
def art6_251_vervreemderAansprakelijk (rechtGaatOver wederpartijKanZichBevrijden : Bool) : Bool := rechtGaatOver && !wederpartijKanZichBevrijden

/-- **Wie een huis koopt met een onderhoudscontract voor de cv, krijgt de garantie erbij en betaalt de termijnen vanaf dat moment**, tenzij hij bedankt. De oude eigenaar is af van het contract als de monteur bij wanbetaling kan stoppen. -/
theorem art6_251_ketel (v n : Nat) : let r : KwalitatiefRecht := {}
    r.gaatOver .overdracht = true ∧ r.verkrijgerBetaalt .overdracht v n = n ∧ ({ r with verkrijgerWeigert := true } : KwalitatiefRecht).verkrijgerBetaalt .overdracht v n = 0 ∧ art6_251_vervreemderAansprakelijk true true = false ∧ r.gaatOver .erfopvolging = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Plichten die met een registergoed meegaan (art. 6:252) -/

/-- Een beding dat een plicht op latere verkrijgers overgaat (art. 6:252 lid 1, 2 en 5). -/
@[artikel "6:252" 1, artikel "6:252" 2, artikel "6:252" 5]
structure KwalitatieveVerplichting where
  goed : Goed
  /-- De plicht is iets te dulden of niet te doen. -/
  duldenOfNietDoen : Bool := true
  notarieleAkte : Bool := true
  /-- Het tijdstip van inschrijving in de openbare registers; `none`: niet ingeschreven. -/
  ingeschrevenOp : Option Dag
  /-- Lid 2: de gerechtigde koos woonplaats in Nederland voor de inschrijving. -/
  woonplaatsGekozen : Bool := true
  /-- Lid 5: de plicht beperkt het recht om het goed te vervreemden of te bezwaren. -/
  beperktVervreemdingOfBezwaring : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:252 lid 1, 2 en 5: heeft het beding kwalitatieve werking? Leeskeuze: de woonplaatskeuze is een plicht, maar geen voorwaarde voor de werking; de tekst zegt "vereist" alleen van akte en inschrijving. -/
@[artikel "6:252" 1, artikel "6:252" 2, artikel "6:252" 5]
def KwalitatieveVerplichting.werkt (k : KwalitatieveVerplichting) : Bool := k.goed.registergoed && k.duldenOfNietDoen && k.notarieleAkte && k.ingeschrevenOp.isSome && !k.beperktVervreemdingOfBezwaring

/-- Tegen wie het beding wordt ingeroepen (art. 6:252 lid 3). -/
@[artikel "6:252" 3]
inductive LatereGerechtigde where
  /-- Onder a: wie een recht op het goed (onder bijzondere titel) of het gebruik ervan kreeg, op deze dag. -/
  | verkrijger (op : Dag)
  /-- Onder b: een beslaglegger; de dag waarop het proces-verbaal is ingeschreven. -/
  | beslaglegger (ingeschreven : Dag)
  /-- Onder c: wie zijn recht kreeg van iemand die volgens a of b niet gebonden was. -/
  | opvolgerVanVrije
  deriving DecidableEq, Repr

/-- Art. 6:252 lid 1 en 3: is hij gebonden? -/
@[artikel "6:252" 1, artikel "6:252" 3]
def KwalitatieveVerplichting.bindt (k : KwalitatieveVerplichting) (g : LatereGerechtigde) : Bool := k.werkt && k.ingeschrevenOp.any fun i => match g with
  | .verkrijger d => decide (i ≤ d)
  | .beslaglegger b => decide (i ≤ b)
  | .opvolgerVanVrije => false

/-- Art. 6:252 lid 4: gaat ook het recht op de tegenprestatie over op wie de plicht krijgt? Alleen voor de tijd erna, en als dat beding ook is ingeschreven. -/
@[artikel "6:252" 4]
def KwalitatieveVerplichting.tegenprestatieNaOvergang (k : KwalitatieveVerplichting) (g : LatereGerechtigde) (tegenprestatieIngeschreven : Bool) (naOvergang : Nat) : Nat := if k.bindt g && tegenprestatieIngeschreven then naOvergang else 0

/-- **"U mag hier niet bouwen" bindt ook de volgende eigenaar, "u moet de heg snoeien" niet.** Een verbod om door te verkopen evenmin. Bij een auto kan dit helemaal niet, want die is geen registergoed. -/
theorem art6_252_bouwverbod (i d : Dag) (h : i ≤ d) : let k : KwalitatieveVerplichting := { goed := voorbeeldGrond, ingeschrevenOp := some i }
    k.bindt (.verkrijger d) = true ∧ ({ k with duldenOfNietDoen := false } : KwalitatieveVerplichting).bindt (.verkrijger d) = false ∧ ({ k with beperktVervreemdingOfBezwaring := true } : KwalitatieveVerplichting).bindt (.verkrijger d) = false ∧
    ({ k with goed := voorbeeldFiets } : KwalitatieveVerplichting).bindt (.verkrijger d) = false := by
  have hr : voorbeeldGrond.registergoed = true := by decide
  have hf : voorbeeldFiets.registergoed = false := by decide
  simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.werkt, hr, hf, h]

/-- **Wie kocht voordat het verbod werd ingeschreven, is vrij, en iedereen die van hem koopt ook**, al staat het dan wel in het register. -/
theorem art6_252_lid3_eerder (k : KwalitatieveVerplichting) (i d : Dag) (h : k.ingeschrevenOp = some i) (hd : d < i) : k.bindt (.verkrijger d) = false ∧ k.bindt (.beslaglegger d) = false ∧ k.bindt .opvolgerVanVrije = false ∧ k.tegenprestatieNaOvergang .opvolgerVanVrije true 100 = 0 := by
  simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.tegenprestatieNaOvergang, h, Nat.not_le.2 hd]

/-! ## Bedingen voor een derde (art. 6:253–6:256) -/

/-- Een beding in een contract ten behoeve van een derde (art. 6:253). -/
@[artikel "6:253" 1, artikel "6:253" 2, artikel "6:253" 3, artikel "6:253" 4]
structure Derdenbeding where
  /-- Lid 1: het strekt ertoe de derde een vordering of een beroep op het contract te geven. -/
  geeftDerdeRecht : Bool := true
  /-- Lid 3: de dag waarop de derde het aan een van beide partijen verklaarde te aanvaarden. -/
  aanvaardOp : Option Dag := none
  /-- Lid 2 en 3: de dag waarop de maker het herriep. -/
  herroepenOp : Option Dag := none
  /-- Lid 4: het is onherroepelijk en voor de derde om niet gemaakt. -/
  onherroepelijkOmNiet : Bool := false
  /-- Lid 4: de dag waarop de derde ervan hoorde, en of hij het onverwijld afwees. -/
  gehoord : Option (Dag × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 6:253 lid 1 en 4: vanaf welke dag het beding is aanvaard; `none`: niet. -/
@[artikel "6:253" 1, artikel "6:253" 2, artikel "6:253" 3, artikel "6:253" 4]
def Derdenbeding.vanaf (b : Derdenbeding) : Option Dag :=
  if !b.geeftDerdeRecht then none
  else
    let stil := if b.onherroepelijkOmNiet then b.gehoord.bind fun (d, afgewezen) => if afgewezen then none else some d else none
    let dag := eerste b.aanvaardOp stil
    if b.onherroepelijkOmNiet then dag else dag.bind fun d => if b.herroepenOp.any (· < d) then none else some d

/-- Art. 6:254 lid 1: vanaf de aanvaarding geldt de derde als partij. Lid 2: strekt het beding daartoe, dan heeft hij ook rechten over de tijd ervoor. -/
@[artikel "6:254" 1, artikel "6:254" 2]
def Derdenbeding.derdeHeeftRechtOver (b : Derdenbeding) (d vandaag : Dag) (strektOokVoorVerleden : Bool) : Bool := b.vanaf.any fun v => decide (v ≤ vandaag) && (decide (v ≤ d) || strektOokVoorVerleden)

/-- **Een begunstigde moet aanvaarden, en tot dan kan de ander zich bedenken.** Is het een onherroepelijk cadeau, dan is zwijgen genoeg. -/
theorem art6_253_cadeau (d h : Dag) (hd : h < d) : ({ aanvaardOp := some d, herroepenOp := some h } : Derdenbeding).vanaf = none ∧ ({ aanvaardOp := some h, herroepenOp := some d } : Derdenbeding).vanaf = some h ∧ ({ gehoord := some (d, false) } : Derdenbeding).vanaf = none ∧
    ({ onherroepelijkOmNiet := true, gehoord := some (d, false), herroepenOp := some h } : Derdenbeding).vanaf = some d ∧ ({ onherroepelijkOmNiet := true, gehoord := some (d, true) } : Derdenbeding).vanaf = none := by
  have h' : ¬ d < h := Nat.not_lt.2 (Nat.le_of_lt hd)
  simp [Derdenbeding.vanaf, eerste, hd, h']

/-- **Als partij kan de derde ook oude rechten hebben, als dat de bedoeling was.** Zonder aanvaarding heeft hij niets. -/
theorem art6_254_verleden (d : Dag) (hd : 0 < d) (s : Bool) : ({ aanvaardOp := some d } : Derdenbeding).derdeHeeftRechtOver 0 d s = s ∧ ({ aanvaardOp := some d } : Derdenbeding).derdeHeeftRechtOver d d s = true ∧ ({} : Derdenbeding).derdeHeeftRechtOver d d s = false := by
  have h0 : ¬ d ≤ 0 := Nat.not_le.2 hd
  simp [Derdenbeding.derdeHeeftRechtOver, Derdenbeding.vanaf, eerste]
  cases s <;> simp_all

/-- Wie er recht heeft als het beding voor de derde geen gevolg heeft (art. 6:255). -/
@[artikel "6:255" 1, artikel "6:255" 2]
inductive Rechthebbende where
  | maker | andereDerde
  /-- Er is nog niemand aangewezen. -/
  | nogNiemand
  deriving DecidableEq, Repr

/-- Art. 6:255: de maker wijst zichzelf of een andere derde aan. Laat hij een redelijke termijn van de wederpartij verlopen, dan geldt hij zelf als aangewezen. -/
@[artikel "6:255" 1, artikel "6:255" 2]
def art6_255_rechthebbende (aangewezen : Option Rechthebbende) (termijnTot : Option Dag) (op : Dag) : Rechthebbende := aangewezen.getD (if termijnTot.any (· < op) then .maker else .nogNiemand)

/-- Art. 6:256: kan de maker nakoming aan de derde vorderen? Ja, tenzij de derde zich daartegen verzet. -/
@[artikel "6:256"]
def art6_256_makerKanVorderen (derdeVerzetZich : Bool) : Bool := !derdeVerzetZich

/-- **Wil de derde niets, dan is de belofte nog niet waardeloos.** Wie haar liet opnemen, kan een ander noemen; zwijgt hij te lang, dan krijgt hij het zelf. -/
theorem art6_255_weigert (u op : Dag) (h : u < op) : art6_255_rechthebbende none (some u) op = .maker ∧ art6_255_rechthebbende (some .andereDerde) (some u) op = .andereDerde ∧ art6_255_rechthebbende none none op = .nogNiemand ∧ art6_256_makerKanVorderen true = false := by
  simp [art6_255_rechthebbende, art6_256_makerKanVorderen, h]

/-! ## De ondergeschikte (art. 6:257) -/

/-- Art. 6:257: kan de ondergeschikte een verweer uit het contract van zijn werkgever inroepen? Als dat contract dat verweer geeft tegen aansprakelijkheid voor zijn gedrag, en de wederpartij hem voor dat gedrag aanspreekt. -/
@[artikel "6:257"]
def art6_257_verweer (contractGeeftWerkgeverVerweer ondergeschikte aangesprokenVoorDatGedrag : Bool) : Bool := contractGeeftWerkgeverVerweer && ondergeschikte && aangesprokenVoorDatGedrag

/-- **De klant kan niet om de voorwaarden heen door de monteur zelf aan te spreken.** Een zelfstandige onderaannemer heeft aan dit artikel niets. -/
theorem art6_257_monteur (v : Bool) : art6_257_verweer v true true = v ∧ art6_257_verweer v false true = false := by cases v <;> decide

/-! ## Wijzigen door de rechter (art. 6:258–6:260) -/

/-- Een verzoek om wijziging wegens onvoorziene omstandigheden (art. 6:258). -/
@[artikel "6:258" 1, artikel "6:258" 2, artikel "6:258" 3]
structure Omstandighedenverzoek where
  /-- Lid 1 en 3: een partij, of wie een recht of plicht uit het contract kreeg. -/
  doorPartijOfOpvolger : Bool := true
  /-- De omstandigheden zijn niet in het contract verdisconteerd. -/
  onvoorzien : Bool
  /-- De wederpartij mag naar redelijkheid en billijkheid geen ongewijzigde instandhouding verwachten (oordeel). -/
  instandhoudingNietTeVerwachten : Bool
  /-- Lid 2: zij komen naar de aard van het contract of de verkeersopvattingen voor rekening van wie zich erop beroept. -/
  voorEigenRekening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:258 lid 1–3: kan de rechter het contract wijzigen of (deels) ontbinden? Hij kan dat ook met terugwerkende kracht doen. -/
@[artikel "6:258" 1, artikel "6:258" 2, artikel "6:258" 3]
def Omstandighedenverzoek.toewijsbaar (o : Omstandighedenverzoek) : Bool := o.doorPartijOfOpvolger && o.onvoorzien && o.instandhoudingNietTeVerwachten && !o.voorEigenRekening

/-- **Een gestegen inkoopprijs is het risico van de verkoper, ook als niemand hem zag aankomen.** Een uitsluiting van het artikel in het contract helpt niemand (art. 6:250). -/
theorem art6_258_inkoopprijs (d i : Bool) : (Omstandighedenverzoek.mk d true i true).toewijsbaar = false ∧ (Omstandighedenverzoek.mk true true true false).toewijsbaar = true ∧ (Omstandighedenverzoek.mk true false i false).toewijsbaar = false ∧ art6_250_afwijkenMag 258 1 = false := by
  cases d <;> cases i <;> decide

/-- Een contract dat een rechthebbende op of gebruiker van een registergoed als zodanig verplicht (art. 6:259). -/
@[artikel "6:259" 1, artikel "6:259" 2]
structure Registergoedcontract where
  goed : Goed
  /-- De prestatie bestaat in of gaat gepaard met het dulden van voortdurend houderschap, zoals bij huur; dan geldt het artikel niet. -/
  duldenHouderschap : Bool := false
  gesloten : Dag
  /-- Lid 2: de dag waarop een eerder beding van dezelfde strekking begon waaraan rechthebbenden of gebruikers waren gebonden. -/
  eerderBedingSinds : Option Dag := none
  /-- Lid 1 onder a: ongewijzigd voortduren is in strijd met het algemeen belang. -/
  strijdAlgemeenBelang : Bool := false
  /-- Lid 2: die strijd is dat het beding een geldend omgevingsplan in de weg staat; dan geldt de termijn niet. -/
  belemmertOmgevingsplan : Bool := false
  /-- Lid 1 onder b: de schuldeiser heeft geen redelijk belang meer, en dat komt waarschijnlijk niet terug. -/
  geenRedelijkBelangMeer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:259: kan de rechter het contract op dag `op` op vordering van de gebondene wijzigen of ontbinden? -/
@[artikel "6:259" 1, artikel "6:259" 2]
def Registergoedcontract.wijzigbaar (r : Registergoedcontract) (op : Dag) : Bool :=
  let begin_ := r.eerderBedingSinds.elim r.gesloten (min r.gesloten)
  r.goed.registergoed && !r.duldenHouderschap && ((r.strijdAlgemeenBelang && (r.belemmertOmgevingsplan || decide (jarenLater begin_ 10 ≤ op))) || r.geenRedelijkBelangMeer)

/-- **Een oud verbod om op je grond te bouwen kan na tien jaar weg als het de gemeenschap schaadt, en meteen als het een omgevingsplan tegenhoudt.** De tijd onder vorige eigenaren telt mee. Verhuur je de grond, dan is dit niet de weg. -/
theorem art6_259_bouwverbod : let r : Registergoedcontract := { goed := voorbeeldGrond, gesloten := Datum.nr ⟨2020, 5, 1⟩, strijdAlgemeenBelang := true }
    let op := Datum.nr ⟨2026, 12, 30⟩
    r.wijzigbaar op = false ∧ r.wijzigbaar (Datum.nr ⟨2030, 5, 1⟩) = true ∧ ({ r with belemmertOmgevingsplan := true } : Registergoedcontract).wijzigbaar op = true ∧ ({ r with eerderBedingSinds := some (Datum.nr ⟨2010, 1, 1⟩) } : Registergoedcontract).wijzigbaar op = true ∧
    ({ r with belemmertOmgevingsplan := true, duldenHouderschap := true } : Registergoedcontract).wijzigbaar op = false := by decide +kernel

/-- Wat de rechter bij toewijzing bepaalt (art. 6:260 lid 1 en 2). -/
@[artikel "6:260" 1, artikel "6:260" 2]
structure Wijzigingsuitspraak where
  uitspraak : Dag
  /-- Lid 1: voorwaarden zijn mogelijk; en of eraan is voldaan. -/
  voorwaardeVervuld : Option Bool := none
  /-- Lid 2: de laatste dag waarop partijen het gewijzigde contract nog met een schriftelijke verklaring helemaal kunnen ontbinden. Alleen bij wijziging of gedeeltelijke ontbinding. -/
  uitstapTot : Option Dag := none
  /-- De dag waarop een partij daarvan schriftelijk gebruikmaakte. -/
  uitgestaptOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Hoe het contract er op een dag voor staat. -/
@[artikel "6:260" 1, artikel "6:260" 2]
inductive Contractstand where
  | ongewijzigd | gewijzigd | geheelOntbonden
  deriving DecidableEq, Repr

/-- Art. 6:260 lid 1 en 2: de wijziging gaat niet in voordat de uitstaptermijn voorbij is. -/
@[artikel "6:260" 1, artikel "6:260" 2]
def Wijzigingsuitspraak.stand (w : Wijzigingsuitspraak) (d : Dag) : Contractstand :=
  if w.voorwaardeVervuld == some false || d < w.uitspraak then .ongewijzigd
  else match w.uitstapTot with
    | none => .gewijzigd
    | some t => if w.uitgestaptOp.any fun u => decide (u ≤ t) && decide (u ≤ d) then .geheelOntbonden else if d ≤ t then .ongewijzigd else .gewijzigd

/-- **Wie het nieuwe contract niet wil, kan er binnen de termijn helemaal uit.** Tot die tijd geldt het oude, daarna het gewijzigde; een dag te laat bedanken helpt niet. -/
theorem art6_260_uitstappen : let w : Wijzigingsuitspraak := { uitspraak := 100, uitstapTot := some 130 }
    w.stand 130 = .ongewijzigd ∧ w.stand 131 = .gewijzigd ∧ ({ w with uitgestaptOp := some 120 } : Wijzigingsuitspraak).stand 125 = .geheelOntbonden ∧ ({ w with uitgestaptOp := some 131 } : Wijzigingsuitspraak).stand 140 = .gewijzigd := by decide

/-- Art. 6:260 lid 3 en 5: kan de uitspraak of een ander feit dat een ingeschreven contract wijzigt of beëindigt, worden ingeschreven? Een uitspraak alleen als zij in kracht van gewijsde is of uitvoerbaar bij voorraad; de verklaringen
van de griffier uit art. 3:17 lid 1 onder e noemt dit artikel niet. -/
@[artikel "6:260" 3, artikel "6:260" 5]
def art6_260_inschrijfbaar (contractIngeschreven : Bool) (f : InschrijfbaarFeit) (inKrachtVanGewijsde : Bool) : Bool := contractIngeschreven && match f with
  | .uitspraak u => u.uitvoerbaarBijVoorraad || inKrachtVanGewijsde
  | _ => true

/-- Art. 6:260 lid 4: wie zijn met een dagvaarding aan de gekozen woonplaats (art. 6:252 lid 2) mee gedagvaard? Alle rechtverkrijgenden die geen nieuwe inschrijving namen. -/
@[artikel "6:260" 4]
def art6_260_lid4_meeGedagvaard (aanGekozenWoonplaats nieuweInschrijving : Bool) : Bool := aanGekozenWoonplaats && !nieuweInschrijving

/-- Art. 6:260 lid 4 met art. 3:29 lid 3: de termijn voor verzet loopt ook als het vonnis niet in persoon is betekend, tenzij de rechter nadere maatregelen beval en daaraan niet is voldaan. Dat geldt alleen voor een verweerder die is `ingeschreven`. -/
@[artikel "6:260" 4]
def art6_260_lid4_verzetTot (m : Betekeningsmaatregel) (ingeschreven inPersoon : Bool) (betekend : Dag) : Option Dag := art3_29_lid3_verzetTot m ingeschreven inPersoon betekend

/-- Art. 6:260 lid 4 met art. 3:29 lid 3, tweede zin: welk middel heeft een rechtverkrijgende? Is hij mee gedagvaard, dan volgt hij de `verweerder` bij wie aan de gekozen woonplaats is gedagvaard. -/
@[artikel "6:260" 4]
def art6_260_lid4_middelRechtverkrijgende (verweerder : Vonnismiddel) (aanGekozenWoonplaats zelfVerschenen nieuweInschrijving : Bool) : Option Vonnismiddel :=
  if art6_260_lid4_meeGedagvaard aanGekozenWoonplaats nieuweInschrijving then art3_29_lid3_middelRechtverkrijgende verweerder zelfVerschenen nieuweInschrijving else none

-- Art. 3:29 lid 2 en lid 3, vierde zin, gelden hier zoals zij er staan. De eerste zin van lid 3 (inschrijven binnen acht dagen) noemt art. 6:260 lid 4 niet.
attribute [artikel "6:260" 4] Voorzorg.magBevolen Belanghebbende.cassatie

/-- **Wie een recht overnam zonder zich in te schrijven, zit aan het proces van zijn voorganger vast.** Verscheen die, dan heeft ook hij alleen hoger beroep; cassatie heeft alleen wie zelf verscheen. De rechter kan voor zijn beslissing maatregelen nemen voor
wie misschien niet is verschenen. -/
theorem art6_260_lid4_overeenkomstig (v : Vonnismiddel) (m z n : Bool) (x : Voorzorg) : art6_260_lid4_middelRechtverkrijgende (art3_29_lid3_middelVerweerder true m) true z false = some .hogerBeroep ∧
    art6_260_lid4_middelRechtverkrijgende (art3_29_lid3_middelVerweerder false false) true false false = some .verzet ∧ art6_260_lid4_middelRechtverkrijgende v true z true = none ∧ art6_260_lid4_middelRechtverkrijgende v false z n = none ∧
    Belanghebbende.verschenen.cassatie = true ∧ Belanghebbende.bijNameNietVerschenen.cassatie = false ∧ x.magBevolen false true = true ∧ x.magBevolen true true = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een gewijzigd contract hoort in het register, maar pas als het vonnis vaststaat of uitvoerbaar bij voorraad is.** Een verklaring van de griffier dat hem van geen rechtsmiddel is gebleken, helpt hier niet. Wie een recht overnam zonder zich in te schrijven, hoort het proces misschien niet, maar is wel gedagvaard. -/
theorem art6_260_register (d : Dag) : let u : RegisterUitspraak := { uitgesproken := d }
    art6_260_inschrijfbaar true (.uitspraak u) false = false ∧ art6_260_inschrijfbaar true (.uitspraak { u with griffierNietGebleken := some (d + 200) }) false = false ∧ art6_260_inschrijfbaar true (.uitspraak u) true = true ∧
    art6_260_inschrijfbaar true (.uitspraak { u with uitvoerbaarBijVoorraad := true }) false = true ∧ art6_260_inschrijfbaar true .rechtshandeling false = true ∧ art6_260_inschrijfbaar false (.uitspraak u) true = false ∧
    art6_260_lid4_meeGedagvaard true false = true ∧ art6_260_lid4_meeGedagvaard true true = false ∧ (art6_260_lid4_verzetTot {} true false d).isSome = true ∧ art6_260_lid4_verzetTot { bevolen := true } true false d = none ∧ art6_260_lid4_verzetTot {} false false d = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (art3_29_brievenbus d false).1, rfl, rfl⟩

/-! ## Grenzen -/

/-- **Een herroeping op de dag van de aanvaarding komt te laat**: herroepen kan "tot de aanvaarding". Leeskeuze: valt beide op één dag, dan gaat de aanvaarding voor (art. 6:253 lid 2). -/
theorem art6_253_zelfdeDag (d : Dag) : ({ aanvaardOp := some d, herroepenOp := some d } : Derdenbeding).vanaf = some d := by simp [Derdenbeding.vanaf, eerste]

/-- **De uitspraak werkt vanaf haar eigen dag, tenzij aan een voorwaarde niet is voldaan, en op de laatste dag van de termijn kan een partij nog weg** (art. 6:260 lid 1 en 2). -/
theorem art6_260_dagen : (Wijzigingsuitspraak.mk 100 none none none).stand 99 = .ongewijzigd ∧ (Wijzigingsuitspraak.mk 100 none none none).stand 100 = .gewijzigd ∧ (Wijzigingsuitspraak.mk 100 (some false) none none).stand 200 = .ongewijzigd ∧
    (Wijzigingsuitspraak.mk 100 none (some 130) (some 130)).stand 130 = .geheelOntbonden := by decide

/-- **De dwingende bepalingen van de afdeling, volledig.** Per artikel de leden waarvan partijen niet mogen afwijken; art. 6:250 gaat alleen over art. 6:251–6:260. -/
theorem art6_250_dwingend : ((List.range 12).map fun i => (250 + i, ([1, 2, 3, 4, 5].filter fun l => !art6_250_afwijkenMag (250 + i) l))) =
    [(250, [1, 2, 3, 4, 5]), (251, [3]), (252, [3]), (253, [1]), (254, []), (255, []), (256, []), (257, [1, 2, 3, 4, 5]), (258, [1, 2, 3, 4, 5]), (259, [1, 2, 3, 4, 5]), (260, [1, 2, 3, 4, 5]), (261, [1, 2, 3, 4, 5])] ∧
    art6_250_afwijkenMag 251 2 true = true := by decide

end Wetgeving.BurgerlijkWetboek
