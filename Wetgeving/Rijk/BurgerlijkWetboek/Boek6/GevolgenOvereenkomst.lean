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

/-- Art. 6:249: gelden de gevolgen ook voor de rechtsopvolger? Onder algemene titel wel, maar niet voor een kind bij een wettelijke verdeling (art. 4:13), en in beide gevallen tenzij uit het contract iets anders volgt (`contractAnders`). Wie onder bijzondere titel verkrijgt, zoals een koper, is op grond van dit artikel nooit gebonden, wat het contract ook zegt; voor hem zijn er art. 6:251 en 6:252. -/
@[artikel "6:249"]
def art6_249_opvolgerGebonden (wijze : Verkrijgingswijze) (kindBijWettelijkeVerdeling : Bool) (contractAnders : Option Bool := none) : Bool := wijze.algemeneTitel && contractAnders.getD !kindBijWettelijkeVerdeling

/-- **Een erfgenaam erft ook de contracten, een koper niet.** Laat een vader een vrouw en een kind na, dan is volgens de wettelijke verdeling alleen zij gebonden; zonder echtgenote wel het kind. -/
theorem art6_249_erfgenaam (n : Nat) : art6_249_opvolgerGebonden .erfopvolging (art4_13_vanToepassing true .geregistreerd (n + 1) false) = false ∧ art6_249_opvolgerGebonden .erfopvolging (art4_13_vanToepassing false .geregistreerd (n + 1) false) = true ∧
    art6_249_opvolgerGebonden .overdracht false = false := by
  have h : Relatie.geregistreerd.echtgenootInTitel3 = true := rfl
  simp [art6_249_opvolgerGebonden, art4_13_vanToepassing, h, Verkrijgingswijze.algemeneTitel]

/-- **"Dit contract geldt ook voor latere kopers" bindt die kopers niet.** Een afspraak kan een erfgenaam uitsluiten, en bij een wettelijke verdeling een kind juist wel binden. -/
theorem art6_249_afspraak (k : Bool) (a : Option Bool) : art6_249_opvolgerGebonden .overdracht k a = false ∧ art6_249_opvolgerGebonden .erfopvolging k (some true) = true ∧ art6_249_opvolgerGebonden .erfopvolging k (some false) = false := ⟨rfl, rfl, rfl⟩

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
  /-- Lid 1: het registergoed behoort toe aan de partij die de plicht op zich neemt. -/
  vanSchuldenaar : Bool := true
  /-- Lid 1: het beding bindt ook wie van de rechthebbende een recht tot gebruik krijgt, zoals een huurder. De wet noemt dat apart ("en dat mede gebonden zullen zijn"). -/
  ookGebruikers : Bool := true
  /-- De plicht is iets te dulden of niet te doen. -/
  duldenOfNietDoen : Bool := true
  notarieleAkte : Bool := true
  /-- De dag van inschrijving in de openbare registers; `none`: niet ingeschreven. -/
  ingeschrevenOp : Option Dag
  /-- Lid 2: de gerechtigde koos woonplaats in Nederland voor de inschrijving. -/
  woonplaatsGekozen : Bool := true
  /-- Lid 5: de plicht beperkt het recht om het goed te vervreemden of te bezwaren. -/
  beperktVervreemdingOfBezwaring : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:252 lid 2, eerste zin: is er een notariële akte, en is die ingeschreven? -/
@[artikel "6:252" 2]
def KwalitatieveVerplichting.akteIngeschreven (k : KwalitatieveVerplichting) : Bool := k.notarieleAkte && k.ingeschrevenOp.isSome

/-- Art. 6:252 lid 1, 2 en 5: heeft het beding kwalitatieve werking? Leeskeuze: de woonplaatskeuze is een plicht, maar geen voorwaarde voor de werking; de tekst zegt "vereist" alleen van akte en inschrijving. -/
@[artikel "6:252" 1, artikel "6:252" 2, artikel "6:252" 5]
def KwalitatieveVerplichting.werkt (k : KwalitatieveVerplichting) : Bool := k.goed.registergoed && k.vanSchuldenaar && k.duldenOfNietDoen && k.akteIngeschreven && !k.beperktVervreemdingOfBezwaring

/-- Tegen wie het beding wordt ingeroepen (art. 6:252 lid 3). -/
@[artikel "6:252" 3]
inductive LatereGerechtigde where
  /-- Lid 1 en lid 3 onder a: wie het goed onder bijzondere titel kreeg, op deze dag. -/
  | verkrijger (op : Dag)
  /-- Lid 1 en lid 3 onder a: wie van de rechthebbende een recht tot gebruik van het goed kreeg, op deze dag, zoals een huurder. -/
  | gebruiker (op : Dag)
  /-- Onder b: een beslaglegger; de dag waarop het proces-verbaal is ingeschreven. -/
  | beslaglegger (ingeschreven : Dag)
  /-- Onder c: wie zijn recht kreeg van iemand die volgens a of b niet gebonden was. -/
  | opvolgerVanVrije
  deriving DecidableEq, Repr

/-- Art. 6:252 lid 1 en 3: is hij gebonden? Een gebruiker alleen als het beding dat zegt. Leeskeuze: valt de inschrijving op dezelfde dag als de verkrijging of het beslag, dan telt zij als eerder. De wet kijkt naar het tijdstip; was de ander die dag eerder, geef hem dan de dag ervoor. -/
@[artikel "6:252" 1, artikel "6:252" 3]
def KwalitatieveVerplichting.bindt (k : KwalitatieveVerplichting) (g : LatereGerechtigde) : Bool := k.werkt && k.ingeschrevenOp.any fun i => match g with
  | .verkrijger d => decide (i ≤ d)
  | .gebruiker d => k.ookGebruikers && decide (i ≤ d)
  | .beslaglegger b => decide (i ≤ b)
  | .opvolgerVanVrije => false

/-- Art. 6:252 lid 4: hoeveel van de tegenprestatie krijgt hij? Het recht daarop gaat mee "bij de overgang van de verplichting", dus alleen naar wie het goed kreeg; een gebruiker is alleen mede gebonden, en een beslaglegger krijgt de plicht niet. Alleen voor de tijd erna, en als dat beding ook is ingeschreven. -/
@[artikel "6:252" 4]
def KwalitatieveVerplichting.tegenprestatieNaOvergang (k : KwalitatieveVerplichting) (g : LatereGerechtigde) (tegenprestatieIngeschreven : Bool) (naOvergang : Nat) : Nat := if (g matches .verkrijger _) && k.bindt g && tegenprestatieIngeschreven then naOvergang else 0

/-- **"U mag hier niet bouwen" bindt ook de volgende eigenaar, "u moet de heg snoeien" niet.** Een verbod om door te verkopen evenmin. Bij een auto kan dit helemaal niet, want die is geen registergoed. -/
theorem art6_252_bouwverbod (i d : Dag) (h : i ≤ d) : let k : KwalitatieveVerplichting := { goed := voorbeeldGrond, ingeschrevenOp := some i }
    k.bindt (.verkrijger d) = true ∧ ({ k with duldenOfNietDoen := false } : KwalitatieveVerplichting).bindt (.verkrijger d) = false ∧ ({ k with beperktVervreemdingOfBezwaring := true } : KwalitatieveVerplichting).bindt (.verkrijger d) = false ∧
    ({ k with goed := voorbeeldFiets } : KwalitatieveVerplichting).bindt (.verkrijger d) = false := by
  have hr : voorbeeldGrond.registergoed = true := by decide
  have hf : voorbeeldFiets.registergoed = false := by decide
  simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.werkt, KwalitatieveVerplichting.akteIngeschreven, hr, hf, h]

/-- **Een huurder kan het pand van zijn verhuurder niet belasten.** Belooft hij bij notariële akte dat daar geen brood wordt verkocht, dan is de latere koper van het pand niet gebonden, ook al staat het in het register. Zonder akte of inschrijving bindt ook de belofte van de eigenaar geen koper. -/
theorem art6_252_nietVanHem (k : KwalitatieveVerplichting) (g : LatereGerechtigde) (h : k.vanSchuldenaar = false ∨ k.notarieleAkte = false ∨ k.ingeschrevenOp = none) : k.werkt = false ∧ k.bindt g = false := by
  rcases h with h | h | h <;> simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.werkt, KwalitatieveVerplichting.akteIngeschreven, h]

/-- **De huurder van de volgende eigenaar mag ook niet bouwen, als het beding dat zegt, maar de vergoeding is voor de eigenaar** (lid 1 en 4). Ook een beslaglegger is gebonden zonder dat hij de tegenprestatie krijgt. -/
theorem art6_252_lid4_tegenprestatie (i d n : Nat) (h : i ≤ d) (o : Bool) : let k : KwalitatieveVerplichting := { goed := voorbeeldGrond, ingeschrevenOp := some i, ookGebruikers := o }
    k.bindt (.gebruiker d) = o ∧ k.bindt (.beslaglegger d) = true ∧ k.tegenprestatieNaOvergang (.verkrijger d) true n = n ∧ k.tegenprestatieNaOvergang (.verkrijger d) false n = 0 ∧ k.tegenprestatieNaOvergang (.gebruiker d) true n = 0 ∧ k.tegenprestatieNaOvergang (.beslaglegger d) true n = 0 := by
  have hr : voorbeeldGrond.registergoed = true := by decide
  simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.werkt, KwalitatieveVerplichting.akteIngeschreven, KwalitatieveVerplichting.tegenprestatieNaOvergang, hr, h]

/-- **Wie kocht voordat het verbod werd ingeschreven, is vrij, en iedereen die van hem koopt ook**, al staat het dan wel in het register. -/
theorem art6_252_lid3_eerder (k : KwalitatieveVerplichting) (i d : Dag) (h : k.ingeschrevenOp = some i) (hd : d < i) : k.bindt (.verkrijger d) = false ∧ k.bindt (.gebruiker d) = false ∧ k.bindt (.beslaglegger d) = false ∧ k.bindt .opvolgerVanVrije = false ∧ k.tegenprestatieNaOvergang .opvolgerVanVrije true 100 = 0 ∧ k.tegenprestatieNaOvergang (.verkrijger d) true 100 = 0 := by
  simp [KwalitatieveVerplichting.bindt, KwalitatieveVerplichting.tegenprestatieNaOvergang, h, Nat.not_le.2 hd]

/-! ## Bedingen voor een derde (art. 6:253–6:256) -/

/-- Wie bij een derdenbeding is betrokken (art. 6:253 lid 3). -/
@[artikel "6:253" 3]
inductive Bedingbetrokkene where
  /-- Wie het beding heeft gemaakt. -/ | maker
  /-- De partij van wie de prestatie is bedongen. -/ | wederpartij
  | derde
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 6:253 lid 3: is een aanvaarding of herroeping van `van` goed gericht? Aan "een van de beide andere betrokkenen". -/
@[artikel "6:253" 3]
def art6_253_lid3_goedGericht (van aan : Bedingbetrokkene) : Bool := aan != van && aan != .buitenstaander

/-- Een beding in een contract ten behoeve van een derde (art. 6:253). -/
@[artikel "6:253" 1, artikel "6:253" 2, artikel "6:253" 3, artikel "6:253" 4]
structure Derdenbeding where
  /-- Lid 1: het strekt ertoe de derde een vordering of een beroep op het contract te geven. -/
  geeftDerdeRecht : Bool := true
  /-- De dag waarop de derde verklaarde het te aanvaarden, en aan wie (lid 3). -/
  aanvaardOp : Option Dag := none
  aanvaardingAan : Bedingbetrokkene := .maker
  /-- Lid 2: de dag waarop de maker het herriep, en aan wie hij dat verklaarde (lid 3). -/
  herroepenOp : Option Dag := none
  herroepingAan : Bedingbetrokkene := .derde
  /-- Lid 4: het beding is onherroepelijk gemaakt. Dan heeft een herroeping geen gevolg; van lid 2 mogen partijen afwijken (art. 6:250). -/
  onherroepelijk : Bool := false
  /-- Lid 4: het is jegens de derde om niet gemaakt. -/
  omNiet : Bool := false
  /-- Lid 4: de dag waarop de derde ervan hoorde, en of hij het onverwijld afwees. -/
  gehoord : Option (Dag × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 6:253: vanaf welke dag het beding is aanvaard; `none`: niet. Zwijgen geldt alleen als aanvaarding als het beding onherroepelijk én om niet is (lid 4). Leeskeuze: wie het beding eerst afwees, kan het later toch nog aanvaarden, zolang niemand anders geldt als aangewezen, ook de maker zelf niet (`art6_255_rechthebbende`); de wet geeft de afwijzing alleen bij lid 4 een gevolg. Andere lezing: na een afwijzing is het beding voor hem voorbij. -/
@[artikel "6:253" 1, artikel "6:253" 2, artikel "6:253" 3, artikel "6:253" 4]
def Derdenbeding.vanaf (b : Derdenbeding) : Option Dag :=
  if !b.geeftDerdeRecht then none
  else
    let verklaard := if art6_253_lid3_goedGericht .derde b.aanvaardingAan then b.aanvaardOp else none
    let stil := if b.onherroepelijk && b.omNiet then b.gehoord.bind fun (d, afgewezen) => if afgewezen then none else some d else none
    let herroepen := if !b.onherroepelijk && art6_253_lid3_goedGericht .maker b.herroepingAan then b.herroepenOp else none
    (eerste verklaard stil).bind fun d => if herroepen.any (· < d) then none else some d

/-- Art. 6:254 lid 1: vanaf de aanvaarding geldt de derde als partij. Lid 2: strekt het beding daartoe, dan heeft hij ook rechten over de tijd ervoor. Of er intussen een ander is aangewezen, staat hier niet; zie `art6_255_rechthebbende`. -/
@[artikel "6:254" 1, artikel "6:254" 2]
def Derdenbeding.derdeHeeftRechtOver (b : Derdenbeding) (d vandaag : Dag) (strektOokVoorVerleden : Bool) : Bool := b.vanaf.any fun v => decide (v ≤ vandaag) && (decide (v ≤ d) || strektOokVoorVerleden)

/-- **Een begunstigde moet aanvaarden, en tot dan kan de ander zich bedenken.** Is het een onherroepelijk cadeau, dan is zwijgen genoeg. -/
theorem art6_253_cadeau (d h : Dag) (hd : h < d) : ({ aanvaardOp := some d, herroepenOp := some h } : Derdenbeding).vanaf = none ∧ ({ aanvaardOp := some h, herroepenOp := some d } : Derdenbeding).vanaf = some h ∧ ({ gehoord := some (d, false) } : Derdenbeding).vanaf = none ∧
    ({ onherroepelijk := true, omNiet := true, gehoord := some (d, false), herroepenOp := some h } : Derdenbeding).vanaf = some d ∧ ({ onherroepelijk := true, omNiet := true, gehoord := some (d, true) } : Derdenbeding).vanaf = none := by
  have h' : ¬ d < h := Nat.not_lt.2 (Nat.le_of_lt hd)
  simp [Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste, hd, h']

/-- **Moet de begunstigde betalen, dan is zwijgen geen aanvaarding, ook niet bij een onherroepelijk beding; maar terugkomen kan de maker dan evenmin.** Is het beding om niet maar herroepelijk, dan is zwijgen ook niet genoeg. Strekt het er niet toe de derde een recht te geven, dan heeft aanvaarden geen zin (lid 1). -/
theorem art6_253_onherroepelijk (h d : Dag) (hd : h < d) : let b : Derdenbeding := { onherroepelijk := true, gehoord := some (h, false) }
    b.vanaf = none ∧ ({ b with aanvaardOp := some d, herroepenOp := some h } : Derdenbeding).vanaf = some d ∧ ({ omNiet := true, gehoord := some (h, false) } : Derdenbeding).vanaf = none ∧ ({ omNiet := true, aanvaardOp := some d, herroepenOp := some h } : Derdenbeding).vanaf = none ∧ ({ geeftDerdeRecht := false, aanvaardOp := some d } : Derdenbeding).vanaf = none := by
  simp [Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste, hd]

/-- **Aanvaarden kan bij elk van beide partijen, herroepen bij de derde en bij de wederpartij.** Een verklaring aan iemand die er niets mee te maken heeft, telt niet (lid 3). -/
theorem art6_253_lid3_gericht (h d : Dag) (hd : h < d) (a : Bedingbetrokkene) : (({ aanvaardOp := some d, aanvaardingAan := a } : Derdenbeding).vanaf = some d ↔ a = .maker ∨ a = .wederpartij) ∧
    (({ aanvaardOp := some d, herroepenOp := some h, herroepingAan := a } : Derdenbeding).vanaf = none ↔ a = .derde ∨ a = .wederpartij) := by
  cases a <;> simp [Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste, hd]

/-- **Als partij kan de derde ook oude rechten hebben, als dat de bedoeling was.** Zonder aanvaarding heeft hij niets. -/
theorem art6_254_verleden (d : Dag) (hd : 0 < d) (s : Bool) : ({ aanvaardOp := some d } : Derdenbeding).derdeHeeftRechtOver 0 d s = s ∧ ({ aanvaardOp := some d } : Derdenbeding).derdeHeeftRechtOver d d s = true ∧ ({} : Derdenbeding).derdeHeeftRechtOver d d s = false := by
  have h0 : ¬ d ≤ 0 := Nat.not_le.2 hd
  simp [Derdenbeding.derdeHeeftRechtOver, Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste]
  cases s <;> simp_all

/-- Wie er recht heeft op wat ten behoeve van een derde is bedongen (art. 6:253 en 6:255). -/
@[artikel "6:255" 1, artikel "6:255" 2]
inductive Rechthebbende where
  /-- De derde die in het beding is genoemd, na zijn aanvaarding. -/
  | derde
  | maker | andereDerde
  /-- Er is nog niemand aangewezen, of het staat nog niet vast dat het beding voor de derde geen gevolg heeft. -/
  | nogNiemand
  deriving DecidableEq, Repr

/-- Een aanwijzing door de maker (art. 6:255 lid 1). -/
@[artikel "6:255" 1]
structure Derdenaanwijzing where
  op : Dag
  /-- Een andere derde; anders wijst hij zichzelf aan. -/
  andereDerde : Bool
  deriving DecidableEq, Repr

/-- Art. 6:255: vanaf welke dag geldt iemand als aangewezen, en wie? `vast`: de dag waarop vast kwam te staan dat het beding voor de derde geen gevolg heeft; pas dan kan de maker aanwijzen (lid 1). Een aanwijzing telt ook alleen binnen de redelijke termijn van de wederpartij (`termijnTot`: de laatste dag). Laat de maker die verlopen, dan geldt hij vanaf de dag erna zelf als aangewezen (lid 2).
Leeskeuzes: een te vroege aanwijzing telt ook later niet, en een termijn die al om was voordat hij kon aanwijzen, was geen termijn "voor de aanwijzing" en heeft geen gevolg. Andere lezing: beide werken alsnog vanaf `vast`. -/
@[artikel "6:255" 1, artikel "6:255" 2]
def art6_255_aangewezen (vast : Dag) (aanwijzing : Option Derdenaanwijzing) (termijnTot : Option Dag) : Option (Dag × Rechthebbende) :=
  let termijn := termijnTot.filter (vast ≤ ·)
  match aanwijzing.filter fun a => decide (vast ≤ a.op) && termijn.all (a.op ≤ ·) with
  | some a => some (a.op, if a.andereDerde then .andereDerde else .maker)
  | none => termijn.map fun t => (t + 1, .maker)

/-- Art. 6:255: wie is op dag `op` rechthebbende? `geenGevolg`: de dag waarop vast kwam te staan dat het beding voor de derde geen gevolg heeft, bijvoorbeeld omdat hij het afwees of omdat het werd herroepen; `none`: dat staat niet vast. Alleen daarna kan er een ander recht hebben. De derde heeft het recht als hij aanvaardde voordat iemand anders gold als aangewezen; daarna komt zijn aanvaarding te laat. Leeskeuze: valt beide op één dag, dan gaat de aanvaarding voor, zoals bij een herroeping. -/
@[artikel "6:255" 1, artikel "6:255" 2]
def art6_255_rechthebbende (b : Derdenbeding) (geenGevolg : Option Dag) (aanwijzing : Option Derdenaanwijzing) (termijnTot : Option Dag) (op : Dag) : Rechthebbende :=
  let ander := (geenGevolg.bind fun vast => art6_255_aangewezen vast aanwijzing termijnTot).filter (·.1 ≤ op)
  if b.vanaf.any fun v => decide (v ≤ op) && ander.all (v ≤ ·.1) then .derde
  else ander.elim .nogNiemand (·.2)

/-- Art. 6:256: kan de maker nakoming aan de derde vorderen? Ja, tenzij de derde zich daartegen verzet. -/
@[artikel "6:256"]
def art6_256_makerKanVorderen (derdeVerzetZich : Bool) : Bool := !derdeVerzetZich

/-- **Wil de derde niets, dan is de belofte nog niet waardeloos.** Wie haar liet opnemen, kan een ander noemen; zwijgt hij te lang, dan krijgt hij het zelf. -/
theorem art6_255_weigert (a u op : Dag) (h : u < op) (ha : a ≤ u) : let wie := art6_255_rechthebbende {} (some 0)
    wie none (some u) op = .maker ∧ wie (some ⟨a, true⟩) (some u) op = .andereDerde ∧ wie (some ⟨a, false⟩) (some u) op = .maker ∧ wie none (some op) op = .nogNiemand ∧ wie none none op = .nogNiemand ∧ wie (some ⟨op, true⟩) none op = .andereDerde ∧ wie (some ⟨op, true⟩) none u = .nogNiemand ∧ art6_256_makerKanVorderen true = false ∧ art6_256_makerKanVorderen false = true := by
  have h1 : a ≤ op := Nat.le_trans ha (Nat.le_of_lt h)
  simp [art6_255_rechthebbende, art6_255_aangewezen, Derdenbeding.vanaf, eerste, art6_256_makerKanVorderen, Option.filter, ha, h1, Nat.not_le.2 h, Nat.succ_le_of_lt h, Nat.not_succ_le_self]

/-- **Een ander noemen na afloop van de termijn helpt niet meer**: dan geldt de maker al als aangewezen (lid 2). -/
theorem art6_255_lid2_teLaat (u a op : Dag) (h : u < a) (ho : u < op) (x : Bool) : art6_255_rechthebbende {} (some 0) (some ⟨a, x⟩) (some u) op = .maker := by
  simp [art6_255_rechthebbende, art6_255_aangewezen, Derdenbeding.vanaf, eerste, Option.filter, Nat.not_le.2 h, Nat.succ_le_of_lt ho]

/-- **Heeft de derde aanvaard, dan kan de maker zijn recht niet meer aan zichzelf of een ander geven** (lid 1): een aanwijzing van daarna telt niet, ook niet als de derde het beding eerder afwees. Zolang nog open is of de derde aanvaardt, kan de maker ook niemand aanwijzen. -/
theorem art6_255_lid1_aanvaard (b : Derdenbeding) (d op : Dag) (h : b.vanaf = some d) (hd : d ≤ op) (g : Option Dag) (x : Bool) (a : Dag) (ha : d ≤ a) (w : Option Derdenaanwijzing) (t : Option Dag) :
    art6_255_rechthebbende b g (some ⟨a, x⟩) none op = .derde ∧ art6_255_rechthebbende b none w t op = .derde ∧ art6_255_rechthebbende {} none w t op = .nogNiemand := by
  refine ⟨?_, by simp [art6_255_rechthebbende, h, hd], by simp [art6_255_rechthebbende, Derdenbeding.vanaf, eerste]⟩
  cases g with
  | none => simp [art6_255_rechthebbende, h, hd]
  | some v => by_cases hao : a ≤ op <;> by_cases hv : v ≤ a <;> simp [art6_255_rechthebbende, art6_255_aangewezen, h, hd, ha, hao, hv, Option.filter]

/-- **Wie eerst bedankt en zich bedenkt, is te laat als de maker intussen een ander noemde.** De derde wijst af op dag 5, de maker noemt op dag 10 een ander, en de derde aanvaardt op dag 20: het recht blijft bij die ander. Zo ook als de maker zelf geldt als aangewezen omdat de termijn op dag 10 afliep. Aanvaardt de derde al op dag 8, dan heeft hij het recht wel. -/
theorem art6_255_lid1_alsnog : let b (dag : Dag) : Derdenbeding := { gehoord := some (5, true), aanvaardOp := some dag }
    ([9, 10, 15, 20, 30].map (art6_255_rechthebbende (b 20) (some 5) (some ⟨10, true⟩) none)) = [.nogNiemand, .andereDerde, .andereDerde, .andereDerde, .andereDerde] ∧ ([10, 11, 20].map (art6_255_rechthebbende (b 20) (some 5) none (some 10))) = [.nogNiemand, .maker, .maker] ∧
    ([7, 8, 10, 30].map (art6_255_rechthebbende (b 8) (some 5) (some ⟨10, true⟩) (some 12))) = [.nogNiemand, .derde, .derde, .derde] ∧ art6_255_rechthebbende (b 10) (some 5) (some ⟨10, true⟩) none 10 = .derde := by decide

/-- **Te vroeg een ander noemen helpt niet.** De maker noemt op dag 5 een ander, maar de derde wijst pas op dag 7 af. Liep er een termijn tot dag 12, dan geldt de maker vanaf dag 13 zelf als aangewezen; zonder termijn is er nog niemand. Noemt hij die ander op dag 7, dan telt het wel. Een termijn die op dag 6 al om was, heeft geen gevolg, ook niet voor een aanwijzing op dag 10; een die op dag 7 eindigt wel (lid 1 en 2). -/
theorem art6_255_teVroeg : let wie := art6_255_rechthebbende { gehoord := some (7, true) } (some 7)
    [6, 7, 12, 13].map (wie (some ⟨5, true⟩) (some 12)) = [.nogNiemand, .nogNiemand, .nogNiemand, .maker] ∧ wie (some ⟨5, true⟩) none 30 = .nogNiemand ∧ [6, 7].map (wie (some ⟨7, true⟩) (some 12)) = [.nogNiemand, .andereDerde] ∧ wie none (some 6) 30 = .nogNiemand ∧ wie (some ⟨10, true⟩) (some 6) 30 = .andereDerde ∧ wie (some ⟨10, true⟩) (some 7) 30 = .maker ∧ wie none (some 7) 8 = .maker := by decide

/-- Voor de dag van zijn aanvaarding heeft de derde nog geen recht. -/
theorem art6_255_voorAanvaarding (b : Derdenbeding) (d op : Dag) (h : b.vanaf = some d) (hd : op < d) (a : Option Derdenaanwijzing) (t : Option Dag) : art6_255_rechthebbende b none a t op = .nogNiemand := by
  simp [art6_255_rechthebbende, h, Nat.not_le.2 hd]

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

/-- Art. 6:258 lid 1–3: kan de rechter het contract wijzigen of (deels) ontbinden? Hij kan dat ook met terugwerkende kracht doen (`Wijzigingsuitspraak.terugTot`). -/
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
  /-- Lid 2: de tijdvakken waarin rechthebbenden op of gebruikers van het goed eerder aan een beding van dezelfde strekking waren gebonden, elk van de eerste dag tot de dag waarop het ophield. Van oud naar nieuw. -/
  eerderGebonden : List (Dag × Dag) := []
  /-- Lid 1 onder a: ongewijzigd voortduren is in strijd met het algemeen belang. -/
  strijdAlgemeenBelang : Bool := false
  /-- Lid 2: die strijd is dat het beding een geldend omgevingsplan in de weg staat; dan geldt de termijn niet. -/
  belemmertOmgevingsplan : Bool := false
  /-- Lid 1 onder b: de schuldeiser heeft geen redelijk belang meer, en dat komt waarschijnlijk niet terug. -/
  geenRedelijkBelangMeer : Bool := false
  deriving DecidableEq, Repr

/-- Voegt tijdvakken die op elkaar aansluiten of elkaar overlappen samen tot één. Zij staan van oud naar nieuw; het einde van een tijdvak telt zelf niet mee. -/
@[artikel "6:259" 2]
def aaneengesloten (nu : Dag × Dag) : List (Dag × Dag) → List (Dag × Dag)
  | [] => [nu]
  | (a, b) :: rest => if a ≤ nu.2 then aaneengesloten (nu.1, max nu.2 b) rest else nu :: aaneengesloten (a, b) rest

/-- De volle kalenderjaren in een tijdvak (hoogstens tien, meer is niet nodig) en de dagen die overblijven. -/
@[artikel "6:259" 2]
def jarenEnDagen (v : Dag × Dag) : Nat × Nat :=
  let jaren := ((List.range 10).filter fun n => decide (jarenLater v.1 (n + 1) ≤ v.2)).length
  (jaren, v.2 - jarenLater v.1 jaren)

/-- De dag in het laatste aaneengesloten tijdvak waarop iemand, met de tijdvakken daarvoor erbij, tien jaar gebonden is. Waren de tien jaar al eerder vol, dan komt er een dag uit van niet later dan het begin van dat tijdvak; `Registergoedcontract.tienJaarOp` maakt daar de dag van het sluiten van. -/
@[artikel "6:259" 2]
def tienJaarGebonden (jaren dagen : Nat) : List (Dag × Dag) → Dag
  | [] => 0
  | [laatste] => jarenLater laatste.1 (10 - jaren) - dagen
  | v :: rest => tienJaarGebonden (jaren + (jarenEnDagen v).1) (dagen + (jarenEnDagen v).2) rest

/-- Art. 6:259 lid 1 onder a en lid 2: de eerste dag vanaf het sluiten waarop de tien jaar om zijn. Waren zij door eerdere tijdvakken al vol, dan is dat de dag van het sluiten zelf: eerder is er geen contract om te wijzigen. Leeskeuze: elk los tijdvak telt in volle kalenderjaren en de dagen die overblijven; de wet zegt niet hoe tijdvakken worden opgeteld. -/
@[artikel "6:259" 1, artikel "6:259" 2]
def Registergoedcontract.tienJaarOp (r : Registergoedcontract) : Dag :=
  match (r.eerderGebonden.filter fun v => decide (v.1 < r.gesloten)) ++ [(r.gesloten, r.gesloten)] with
  | [] => 0
  | v :: rest => max r.gesloten (tienJaarGebonden 0 0 (aaneengesloten v rest))

/-- Art. 6:259: kan de rechter het contract op dag `op` op vordering van de gebondene wijzigen of ontbinden? De tien jaar van lid 1 onder a lopen vanaf het sluiten; eerdere tijd waarin iemand echt gebonden was, telt mee (lid 2), maar een onderbreking niet. -/
@[artikel "6:259" 1, artikel "6:259" 2]
def Registergoedcontract.wijzigbaar (r : Registergoedcontract) (op : Dag) : Bool :=
  r.goed.registergoed && !r.duldenHouderschap && ((r.strijdAlgemeenBelang && (r.belemmertOmgevingsplan || decide (r.tienJaarOp ≤ op))) || r.geenRedelijkBelangMeer)

/-- **Een oud verbod om op je grond te bouwen kan na tien jaar weg als het de gemeenschap schaadt, en meteen als het een omgevingsplan tegenhoudt.** De tijd onder vorige eigenaren telt mee. Verhuur je de grond, dan is dit niet de weg. -/
theorem art6_259_bouwverbod : let r : Registergoedcontract := { goed := voorbeeldGrond, gesloten := Datum.nr ⟨2020, 5, 1⟩, strijdAlgemeenBelang := true }
    let op := Datum.nr ⟨2026, 12, 30⟩
    r.wijzigbaar op = false ∧ r.wijzigbaar (Datum.nr ⟨2030, 5, 1⟩) = true ∧ ({ r with belemmertOmgevingsplan := true } : Registergoedcontract).wijzigbaar op = true ∧ ({ r with eerderGebonden := [(Datum.nr ⟨2010, 1, 1⟩, r.gesloten)] } : Registergoedcontract).wijzigbaar op = true ∧
    ({ r with belemmertOmgevingsplan := true, duldenHouderschap := true } : Registergoedcontract).wijzigbaar op = false := by decide +kernel

/-- **Was de grond jaren vrij, dan tellen die jaren niet mee.** Gold een eerder verbod van 2010 tot 2012 en een nieuw sinds 2020, dan is er eind 2026 nog geen negen jaar om, en begin 2028 wel tien. Tijdvakken van een eigenaar en zijn huurder die samenvallen, tellen één keer. -/
theorem art6_259_lid2_onderbreking : let jan (jaar : Nat) := Datum.nr ⟨jaar, 1, 1⟩; let r : Registergoedcontract := { goed := voorbeeldGrond, gesloten := jan 2020, strijdAlgemeenBelang := true, eerderGebonden := [(jan 2010, jan 2012)] }
    r.wijzigbaar (Datum.nr ⟨2026, 12, 30⟩) = false ∧ r.wijzigbaar (Datum.nr ⟨2027, 12, 31⟩) = false ∧ r.wijzigbaar (Datum.nr ⟨2028, 1, 1⟩) = true ∧ { r with eerderGebonden := [(jan 2010, jan 2012), (jan 2010, jan 2012)] }.wijzigbaar (Datum.nr ⟨2026, 12, 30⟩) = false ∧
    aaneengesloten (1, 5) [(3, 8), (4, 6), (8, 9), (12, 30)] = [(1, 9), (12, 30)] := by decide +kernel

/-- **Een schrikkeldag maakt de tien jaar niet korter.** Een jaar gebonden in 2012 (366 dagen) en weer sinds 1 januari 2019: de tien jaar zijn om op 1 januari 2028. Sluit het nieuwe contract aan op het oude, dan loopt de termijn gewoon door vanaf het begin van het oude. Wat minder is dan een jaar, telt als dagen mee. Een tijdvak van na het sluiten voegt niets toe. -/
theorem art6_259_lid2_kalenderjaren : let r (g : Datum) (l : List (Datum × Datum)) : Dag := ({ goed := voorbeeldGrond, gesloten := g.nr, eerderGebonden := l.map fun v => (v.1.nr, v.2.nr) } : Registergoedcontract).tienJaarOp
    r ⟨2019, 1, 1⟩ [(⟨2012, 1, 1⟩, ⟨2013, 1, 1⟩)] = Datum.nr ⟨2028, 1, 1⟩ ∧ r ⟨2020, 4, 1⟩ [(⟨2015, 2, 1⟩, ⟨2020, 4, 1⟩)] = Datum.nr ⟨2025, 2, 1⟩ ∧ r ⟨2020, 4, 1⟩ [(⟨2015, 2, 1⟩, ⟨2017, 1, 1⟩), (⟨2017, 1, 1⟩, ⟨2030, 1, 1⟩)] = Datum.nr ⟨2025, 2, 1⟩ ∧
    r ⟨2020, 1, 1⟩ [(⟨2015, 1, 1⟩, ⟨2015, 1, 31⟩), (⟨2017, 1, 1⟩, ⟨2017, 1, 11⟩)] = Datum.nr ⟨2030, 1, 1⟩ - 40 ∧ r ⟨2020, 1, 1⟩ [(⟨2021, 1, 1⟩, ⟨2022, 1, 1⟩)] = Datum.nr ⟨2030, 1, 1⟩ ∧ r ⟨2020, 1, 1⟩ [(⟨2010, 1, 1⟩, ⟨2011, 1, 1⟩), (⟨2013, 1, 1⟩, ⟨2014, 1, 1⟩)] = Datum.nr ⟨2028, 1, 1⟩ := by decide +kernel

/-- **Voor het sluiten valt er niets te wijzigen, hoe lang het oude verbod ook gold.** Was de grond van 2001 tot 2015 gebonden en is er sinds 2020 een nieuw contract, dan kan de rechter dat vanaf de eerste dag wijzigen, en niet op een dag in 2017. Zo ook als het oude beding van 2001 gewoon doorloopt, of als losse tijdvakken samen al tien jaar waren. -/
theorem art6_259_lid2_alVol : let jan (jaar : Nat) := Datum.nr ⟨jaar, 1, 1⟩; let r (l : List (Dag × Dag)) : Registergoedcontract := { goed := voorbeeldGrond, gesloten := jan 2020, strijdAlgemeenBelang := true, eerderGebonden := l }
    [[(jan 2001, jan 2015)], [(jan 2001, jan 2020)], [(jan 2001, jan 2030)], [(jan 2001, jan 2007), (jan 2009, jan 2015)]].map (fun l => ((r l).tienJaarOp == jan 2020, (r l).wijzigbaar (jan 2017), (r l).wijzigbaar (jan 2020))) = List.replicate 4 (true, false, true) := by decide +kernel

/-- De tien jaar zijn nooit om voor het sluiten: gaat het alleen om strijd met het algemeen belang die niet in een omgevingsplan zit, dan kan de rechter het contract op een eerdere dag niet wijzigen. -/
theorem art6_259_nietVoorSluiten (r : Registergoedcontract) (op : Dag) (h : op < r.gesloten) (h1 : r.belemmertOmgevingsplan = false) (h2 : r.geenRedelijkBelangMeer = false) : r.gesloten ≤ r.tienJaarOp ∧ r.wijzigbaar op = false := by
  have hm : r.gesloten ≤ r.tienJaarOp := by
    unfold Registergoedcontract.tienJaarOp
    split
    · next h0 => simp at h0
    · exact Nat.le_max_left ..
  exact ⟨hm, by simp [Registergoedcontract.wijzigbaar, h1, h2, Nat.not_le.2 (Nat.lt_of_lt_of_le h hm)]⟩

/-- Op welk artikel de uitspraak steunt. -/
@[artikel "6:258" 1, artikel "6:259" 1]
inductive Wijzigingsartikel where
  /-- Art. 6:258. -/ | onvoorzieneOmstandigheden
  /-- Art. 6:259. -/ | registergoed
  deriving DecidableEq, Repr

/-- Wat de rechter bij toewijzing bepaalt (art. 6:258 lid 1 en 6:260 lid 1 en 2). -/
@[artikel "6:260" 1, artikel "6:260" 2]
structure Wijzigingsuitspraak where
  uitspraak : Dag
  /-- Lid 1: voorwaarden zijn mogelijk; en of eraan is voldaan. -/
  voorwaardeVervuld : Option Bool := none
  /-- Lid 2: de laatste dag waarop partijen het gewijzigde contract nog met een schriftelijke verklaring helemaal kunnen ontbinden. Alleen bij wijziging of gedeeltelijke ontbinding. -/
  uitstapTot : Option Dag := none
  /-- De dag waarop een partij daarvan schriftelijk gebruikmaakte. -/
  uitgestaptOp : Option Dag := none
  /-- Lid 2: de rechter gaf de partij die dat deed deze bevoegdheid ("een of meer der partijen"). -/
  uitstapperAangewezen : Bool := true
  /-- Art. 6:258 lid 1 en 6:259 lid 1: de rechter ontbindt het contract zelf geheel. Lid 2 geldt dan niet. -/
  geheelDoorRechter : Bool := false
  grond : Wijzigingsartikel := .onvoorzieneOmstandigheden
  /-- Art. 6:258 lid 1, tweede zin: de rechter verleent zijn wijziging of ontbinding terugwerkende kracht tot deze dag. Art. 6:259 kent dat niet; daar telt deze dag niet mee. Een dag na de gewone ingang stelt niets uit: een latere ingang is hier niet uit te drukken. -/
  terugTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Hoe het contract er op een dag voor staat. -/
@[artikel "6:260" 1, artikel "6:260" 2]
inductive Contractstand where
  | ongewijzigd | gewijzigd | geheelOntbonden
  deriving DecidableEq, Repr

/-- Art. 6:260 lid 2: de dag waarop een partij het contract binnen de termijn geheel ontbond; `none`: dat is niet (geldig) gebeurd. -/
@[artikel "6:260" 2]
def Wijzigingsuitspraak.uitstap (w : Wijzigingsuitspraak) : Option Dag :=
  if w.geheelDoorRechter || !w.uitstapperAangewezen then none else w.uitgestaptOp.filter fun u => decide (w.uitspraak ≤ u) && w.uitstapTot.any (u ≤ ·)

/-- Art. 6:258 lid 1 en 6:260 lid 1 en 2: wat geldt er op dag `d`, naar wat dan is uitgesproken en verklaard? De wijziging gaat niet in voordat de uitstaptermijn voorbij is. Voor wat eerder moest gebeuren, zie `standVoor`. -/
@[artikel "6:258" 1, artikel "6:260" 1, artikel "6:260" 2]
def Wijzigingsuitspraak.stand (w : Wijzigingsuitspraak) (d : Dag) : Contractstand :=
  if w.voorwaardeVervuld == some false || d < w.uitspraak then .ongewijzigd
  else if w.geheelDoorRechter || w.uitstap.any (· ≤ d) then .geheelOntbonden
  else if w.uitstapTot.any (d ≤ ·) then .ongewijzigd else .gewijzigd

/-- De eerste dag waarvoor de wijziging of ontbinding telt. Terugwerkende kracht kan de rechter alleen verlenen aan "de wijziging of ontbinding" van art. 6:258 lid 1, dus aan wat hij zelf uitspreekt. Stapt een partij er op grond van art. 6:260 lid 2 uit, dan ontbindt niet de rechter maar haar "schriftelijke verklaring", en die werkt vanaf haar eigen dag; de wijziging van de rechter is dan nooit ingetreden. Andere lezing: de rechter kan bepalen dat ook die ontbinding terugwerkt. -/
@[artikel "6:258" 1, artikel "6:260" 2]
def Wijzigingsuitspraak.werktVanaf (w : Wijzigingsuitspraak) : Dag := match w.uitstap with
  | some u => u
  | none =>
    let gewoon := if w.geheelDoorRechter then w.uitspraak else w.uitstapTot.elim w.uitspraak (· + 1)
    if w.grond == .onvoorzieneOmstandigheden then w.terugTot.elim gewoon (min gewoon) else gewoon

/-- Art. 6:258 lid 1, tweede zin, met art. 6:260: welk contract geldt voor een prestatie van dag `prestatie`, bekeken op dag `bekekenOp`? Is de uitspraak ingegaan en werkt zij terug, dan ook voor een dag van voor de uitspraak. -/
@[artikel "6:258" 1, artikel "6:260" 2]
def Wijzigingsuitspraak.standVoor (w : Wijzigingsuitspraak) (prestatie bekekenOp : Dag) : Contractstand := if prestatie < w.werktVanaf then .ongewijzigd else w.stand bekekenOp

/-- **De rechter kan de huurprijs ook voor de afgelopen maanden verlagen.** Zegt hij niets over terugwerkende kracht, dan geldt voor de tijd voor de uitspraak het oude contract, en bij een uitstaptermijn ook voor de dagen daarvan. Zolang de uitspraak er niet is of die termijn loopt, is er nog niets veranderd. Een dag na de uitspraak is geen terugwerkende kracht en stelt niets uit. -/
theorem art6_258_terugwerkend : let w : Wijzigingsuitspraak := { uitspraak := 100 }; let terug : Wijzigingsuitspraak := { w with terugTot := some 50 }
    terug.standVoor 60 100 = .gewijzigd ∧ terug.standVoor 50 100 = .gewijzigd ∧ terug.standVoor 49 100 = .ongewijzigd ∧ terug.standVoor 60 99 = .ongewijzigd ∧ ({ w with terugTot := some 150 } : Wijzigingsuitspraak).standVoor 120 200 = .gewijzigd ∧ w.standVoor 60 200 = .ongewijzigd ∧ w.standVoor 100 200 = .gewijzigd ∧
    ({ w with uitstapTot := some 130 } : Wijzigingsuitspraak).standVoor 130 200 = .ongewijzigd ∧ ({ w with uitstapTot := some 130 } : Wijzigingsuitspraak).standVoor 131 200 = .gewijzigd ∧ ({ terug with uitstapTot := some 130 } : Wijzigingsuitspraak).standVoor 60 130 = .ongewijzigd ∧ ({ terug with uitstapTot := some 130 } : Wijzigingsuitspraak).standVoor 60 131 = .gewijzigd ∧
    ({ w with uitstapTot := some 130, uitgestaptOp := some 120 } : Wijzigingsuitspraak).standVoor 119 200 = .ongewijzigd ∧ ({ w with uitstapTot := some 130, uitgestaptOp := some 120 } : Wijzigingsuitspraak).standVoor 120 200 = .geheelOntbonden := by decide

/-- **Wie er zelf uitstapt, stapt er niet met terugwerkende kracht uit** (art. 6:260 lid 2). Verlaagde de rechter de prijs vanaf dag 50 en ontbindt een partij het contract op dag 120, dan geldt voor de tijd tot dag 120 het oude contract. Ontbindt de rechter het zelf geheel, dan kan dat wel terugwerken (art. 6:258 lid 1). -/
theorem art6_260_lid2_nietTerug (p op : Dag) (hp : p < 120) : ({ uitspraak := 100, terugTot := some 50, uitstapTot := some 130, uitgestaptOp := some 120 } : Wijzigingsuitspraak).standVoor p op = .ongewijzigd ∧
    ({ uitspraak := 100, terugTot := some 50, uitstapTot := some 130, uitgestaptOp := some 120 } : Wijzigingsuitspraak).standVoor 120 200 = .geheelOntbonden ∧ ({ uitspraak := 100, terugTot := some 50, geheelDoorRechter := true } : Wijzigingsuitspraak).standVoor 60 100 = .geheelOntbonden := by
  refine ⟨?_, by decide, by decide⟩
  have h : ({ uitspraak := 100, terugTot := some 50, uitstapTot := some 130, uitgestaptOp := some 120 } : Wijzigingsuitspraak).werktVanaf = 120 := by decide
  simp [Wijzigingsuitspraak.standVoor, h, hp]

/-- **Een oud bouwverbod kan de rechter niet met terugwerkende kracht schrappen.** Alleen art. 6:258 kent terugwerkende kracht, art. 6:259 niet: wat de rechter daarover ook bepaalt, de uitkomst is dezelfde als zonder. -/
theorem art6_259_nietTerug (w : Wijzigingsuitspraak) (t p op : Dag) (h : w.grond = .registergoed) : ({ w with terugTot := some t } : Wijzigingsuitspraak).standVoor p op = ({ w with terugTot := none } : Wijzigingsuitspraak).standVoor p op ∧
    ({ uitspraak := 100, grond := .registergoed, geheelDoorRechter := true, terugTot := some 50 } : Wijzigingsuitspraak).standVoor 60 100 = .ongewijzigd := by
  refine ⟨?_, by decide⟩
  cases w; simp_all [Wijzigingsuitspraak.standVoor, Wijzigingsuitspraak.werktVanaf, Wijzigingsuitspraak.uitstap, Wijzigingsuitspraak.stand]

/-- **Uitstappen kan vanaf de dag van de uitspraak tot en met de laatste dag die de rechter gaf** (art. 6:260 lid 2). Gaf hij geen termijn, dan heeft de verklaring van een partij geen gevolg: het contract is gewijzigd en blijft bestaan. -/
theorem art6_260_lid2_wanneer : let stand (tot : Option Dag) (verklaring : Dag) := ({ uitspraak := 100, uitstapTot := tot, uitgestaptOp := some verklaring } : Wijzigingsuitspraak).stand 140
    stand (some 130) 99 = .gewijzigd ∧ stand (some 130) 100 = .geheelOntbonden ∧ stand (some 130) 130 = .geheelOntbonden ∧ stand (some 130) 131 = .gewijzigd ∧ stand none 120 = .gewijzigd := by decide

/-- **Alleen de partij die de rechter noemde, kan eruit stappen**, en ontbindt de rechter het contract zelf geheel, dan is het vanaf zijn uitspraak weg, zonder uitstaptermijn (art. 6:260 lid 2). Een verklaring van voor de uitspraak telt niet. -/
theorem art6_260_lid2_wieMag : let w : Wijzigingsuitspraak := { uitspraak := 100, uitstapTot := some 130, uitgestaptOp := some 120, uitstapperAangewezen := false }; let geheel : Wijzigingsuitspraak := { uitspraak := 100, uitstapTot := some 130, geheelDoorRechter := true }
    w.stand 125 = .ongewijzigd ∧ w.stand 131 = .gewijzigd ∧ geheel.stand 99 = .ongewijzigd ∧ geheel.stand 100 = .geheelOntbonden ∧ geheel.stand 131 = .geheelOntbonden ∧ geheel.standVoor 99 131 = .ongewijzigd ∧ geheel.standVoor 100 131 = .geheelOntbonden ∧
    ({ geheel with uitgestaptOp := some 120 } : Wijzigingsuitspraak).standVoor 110 131 = .geheelOntbonden ∧
    ({ w with uitstapperAangewezen := true } : Wijzigingsuitspraak).stand 125 = .geheelOntbonden ∧ ({ w with uitstapperAangewezen := true, uitgestaptOp := some 99 } : Wijzigingsuitspraak).stand 125 = .ongewijzigd := by decide

/-- **Wie het nieuwe contract niet wil, kan er binnen de termijn helemaal uit.** Tot die tijd geldt het oude, daarna het gewijzigde; een dag te laat bedanken helpt niet. -/
theorem art6_260_uitstappen : let w : Wijzigingsuitspraak := { uitspraak := 100, uitstapTot := some 130 }
    w.stand 130 = .ongewijzigd ∧ w.stand 131 = .gewijzigd ∧ ({ w with uitgestaptOp := some 120 } : Wijzigingsuitspraak).stand 125 = .geheelOntbonden ∧ ({ w with uitgestaptOp := some 131 } : Wijzigingsuitspraak).stand 140 = .gewijzigd := by decide

/-- Art. 6:260 lid 3 en 5: kan de uitspraak of een ander feit worden ingeschreven? Het contract moet zijn ingeschreven en het feit moet het wijzigen of beëindigen. Een uitspraak alleen als zij in kracht van gewijsde is of uitvoerbaar bij voorraad; de verklaringen
van de griffier uit art. 3:17 lid 1 onder e noemt dit artikel niet. -/
@[artikel "6:260" 3, artikel "6:260" 5]
def art6_260_inschrijfbaar (contractIngeschreven wijzigtOfBeeindigt : Bool) (f : InschrijfbaarFeit) (inKrachtVanGewijsde : Bool) : Bool := contractIngeschreven && wijzigtOfBeeindigt && match f with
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

/-- **Een partij die van naam verandert, verandert het contract niet**: dat feit is niet op grond van art. 6:260 lid 5 in te schrijven (wel op grond van art. 3:17). -/
theorem art6_260_lid5_naam (f : InschrijfbaarFeit) (k : Bool) : art6_260_inschrijfbaar true false f k = false ∧ InschrijfbaarFeit.naamsverandering.inschrijfbaar false = true := ⟨rfl, rfl⟩

/-- **De wet wijst voor de gekozen woonplaats naar de verkeerde zin.** Art. 6:260 lid 4 spreekt van de "overeenkomstig artikel 252 lid 2, eerste zin, gekozen woonplaats", maar de eerste zin gaat over de akte en de inschrijving; de woonplaatskeuze staat in de tweede. Aan de eerste zin kan dus zijn voldaan zonder dat er een gekozen woonplaats is om aan te dagvaarden. De regels hier rekenen met de tweede zin. (`verkeerdeVerwijzing` kent geen zinnen: wat er staat en wat is bedoeld, is daar allebei art. 6:252 lid 2.) -/
theorem art6_260_lid4_verkeerdeZin (k : KwalitatieveVerplichting) (w : Bool) : ({ k with woonplaatsGekozen := w } : KwalitatieveVerplichting).akteIngeschreven = k.akteIngeschreven ∧ art6_260_lid4_meeGedagvaard ({ k with woonplaatsGekozen := false } : KwalitatieveVerplichting).woonplaatsGekozen false = false := ⟨rfl, rfl⟩

/-- **Wie een recht overnam zonder zich in te schrijven, zit aan het proces van zijn voorganger vast.** Verscheen die, dan heeft ook hij alleen hoger beroep; cassatie heeft alleen wie zelf verscheen. De rechter kan voor zijn beslissing maatregelen nemen voor
wie misschien niet is verschenen. -/
theorem art6_260_lid4_overeenkomstig (v : Vonnismiddel) (m z n : Bool) (x : Voorzorg) : art6_260_lid4_middelRechtverkrijgende (art3_29_lid3_middelVerweerder true m) true z false = some .hogerBeroep ∧
    art6_260_lid4_middelRechtverkrijgende (art3_29_lid3_middelVerweerder false false) true false false = some .verzet ∧ art6_260_lid4_middelRechtverkrijgende v true z true = none ∧ art6_260_lid4_middelRechtverkrijgende v false z n = none ∧
    Belanghebbende.verschenen.cassatie = true ∧ Belanghebbende.bijNameNietVerschenen.cassatie = false ∧ x.magBevolen false true = true ∧ x.magBevolen true true = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een gewijzigd contract hoort in het register, maar pas als het vonnis vaststaat of uitvoerbaar bij voorraad is.** Een verklaring van de griffier dat hem van geen rechtsmiddel is gebleken, helpt hier niet. Wie een recht overnam zonder zich in te schrijven, hoort het proces misschien niet, maar is wel gedagvaard. -/
theorem art6_260_register (d : Dag) : let u : RegisterUitspraak := { uitgesproken := d }
    art6_260_inschrijfbaar true true (.uitspraak u) false = false ∧ art6_260_inschrijfbaar true true (.uitspraak { u with griffierNietGebleken := some (d + 200) }) false = false ∧ art6_260_inschrijfbaar true true (.uitspraak u) true = true ∧
    art6_260_inschrijfbaar true true (.uitspraak { u with uitvoerbaarBijVoorraad := true }) false = true ∧ art6_260_inschrijfbaar true true .rechtshandeling false = true ∧ art6_260_inschrijfbaar false true (.uitspraak u) true = false ∧
    art6_260_lid4_meeGedagvaard true false = true ∧ art6_260_lid4_meeGedagvaard true true = false ∧ (art6_260_lid4_verzetTot {} true false d).isSome = true ∧ art6_260_lid4_verzetTot { bevolen := true } true false d = none ∧ art6_260_lid4_verzetTot {} false false d = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, (art3_29_brievenbus d false).1, rfl, rfl⟩

/-! ## Grenzen -/

/-- **Een herroeping op de dag van de aanvaarding komt te laat**: herroepen kan "tot de aanvaarding". Leeskeuze: valt beide op één dag, dan gaat de aanvaarding voor (art. 6:253 lid 2). -/
theorem art6_253_zelfdeDag (d : Dag) : ({ aanvaardOp := some d, herroepenOp := some d } : Derdenbeding).vanaf = some d := by simp [Derdenbeding.vanaf, art6_253_lid3_goedGericht, eerste]

/-- **Zonder terugwerkende kracht of uitstaptermijn werkt de uitspraak vanaf haar eigen dag, tenzij aan een voorwaarde niet is voldaan, en op de laatste dag van de termijn kan een partij nog weg** (art. 6:260 lid 1 en 2). -/
theorem art6_260_dagen : ({ uitspraak := 100 } : Wijzigingsuitspraak).stand 99 = .ongewijzigd ∧ ({ uitspraak := 100 } : Wijzigingsuitspraak).stand 100 = .gewijzigd ∧ ({ uitspraak := 100, voorwaardeVervuld := some false } : Wijzigingsuitspraak).stand 200 = .ongewijzigd ∧
    ({ uitspraak := 100, uitstapTot := some 130, uitgestaptOp := some 130 } : Wijzigingsuitspraak).stand 130 = .geheelOntbonden := by decide

/-- **De dwingende bepalingen van de afdeling, volledig.** Per artikel de leden waarvan partijen niet mogen afwijken; art. 6:250 gaat alleen over art. 6:251–6:260. -/
theorem art6_250_dwingend : ((List.range 12).map fun i => (250 + i, ([1, 2, 3, 4, 5].filter fun l => !art6_250_afwijkenMag (250 + i) l))) =
    [(250, [1, 2, 3, 4, 5]), (251, [3]), (252, [3]), (253, [1]), (254, []), (255, []), (256, []), (257, [1, 2, 3, 4, 5]), (258, [1, 2, 3, 4, 5]), (259, [1, 2, 3, 4, 5]), (260, [1, 2, 3, 4, 5]), (261, [1, 2, 3, 4, 5])] ∧
    art6_250_afwijkenMag 251 2 true = true := by decide

end Wetgeving.BurgerlijkWetboek
