import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap

/-!
# Burgerlijk Wetboek Boek 1, titel 9 en 10: echtscheiding en scheiding van tafel en bed (art. 1:149–1:183)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De duur van partneralimentatie (art. 1:157) is die van na 1 januari 2020. De AOW-leeftijd komt als datum binnen: art. 7a van de Algemene Ouderdomswet staat nog niet in Lean. De schade van art. 1:164 en 1:174 staat bij `Benadeling` in
`Boek1/Gemeenschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het verzoek (art. 1:150–1:155) -/

/-- Wat er door de scheiding gebeurt met het vooruitzicht van de ander op uitkeringen als de verzoeker eerder overlijdt, zoals een nabestaandenpensioen. -/
@[artikel "1:153" 1, artikel "1:180" 1]
inductive Vooruitzicht where
  /-- Er was niets te verwachten, of het blijft gelijk. -/
  | blijft
  | nietErnstigMinder
  | inErnstigeMateMinder
  | gaatTeloor
  deriving DecidableEq, Repr

/-- Het verweer van de andere echtgenoot. -/
@[artikel "1:153" 1, artikel "1:153" 2, artikel "1:180" 1, artikel "1:180" 2]
structure Pensioenverweer where
  vooruitzicht : Vooruitzicht
  /-- Hij voert "deswege tegen dat verzoek verweer". -/
  gevoerd : Bool := true
  /-- Lid 2 onder a: "redelijkerwijs te verwachten is dat de andere echtgenoot zelf voor dat geval voldoende voorzieningen kan treffen". -/
  kanZelfVoorzien : Bool := false
  /-- Er is een voorziening getroffen; `some true` als die "ten opzichte van beide echtgenoten billijk is te achten". -/
  voorziening : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 1:153 en 1:180: houdt het verweer de toewijzing tegen, tot er een billijke voorziening is? `uitzonderingB`: lid 2 onder b, dat in de twee artikelen verschilt. -/
@[artikel "1:153" 1, artikel "1:153" 2, artikel "1:180" 1, artikel "1:180" 2]
def Pensioenverweer.houdtTegen (p : Pensioenverweer) (uitzonderingB : Bool) : Bool :=
  (p.vooruitzicht == .inErnstigeMateMinder || p.vooruitzicht == .gaatTeloor) && p.gevoerd && !p.kanZelfVoorzien && !uitzonderingB && p.voorziening != some true

/-- Wat de rechter met het verzoek doet. -/
@[artikel "1:153" 1, artikel "1:180" 1]
inductive Verzoekbeslissing where
  | toewijzen
  /-- Nog niet toewijzen: eerst moet er een voorziening zijn. "De rechter kan daartoe een termijn stellen." -/
  | eerstVoorziening
  | afwijzen
  deriving DecidableEq, Repr

/-- Art. 1:153 lid 1 en 1:180 lid 1, laatste zin: kan de rechter een termijn stellen? Alleen om een voorziening te treffen. -/
@[artikel "1:153" 1, artikel "1:180" 1]
def Verzoekbeslissing.termijnMogelijk (b : Verzoekbeslissing) : Bool := b == .eerstVoorziening

/-- Hoe de scheiding wordt verzocht (art. 1:150, 1:151 en 1:154). -/
@[artikel "1:150", artikel "1:151", artikel "1:154" 1, artikel "1:154" 2]
inductive Verzoekwijze where
  /-- Door een van beiden. `duurzaamOntwricht`: de rechter stelt dat vast. `aanVerweerderTeWijten`: de ontwrichting is "in overwegende mate te wijten [...] aan de andere echtgenoot" (art. 1:153 lid 2 onder b). -/
  | eenzijdig (duurzaamOntwricht : Bool) (verweer : Option Pensioenverweer) (aanVerweerderTeWijten : Bool)
  /-- Samen. `beiderOordeel`: het verzoek is gegrond "op hun beider oordeel dat het huwelijk duurzaam ontwricht is". `intrekkingen`: wanneer een van hen het introk. -/
  | gemeenschappelijk (beiderOordeel : Bool) (intrekkingen : List Afgiftetijdstip)
  deriving DecidableEq, Repr

/-- Art. 1:154 lid 2 en 1:182: is een gemeenschappelijk verzoek ingetrokken? Ieder kan dat "tot op het tijdstip der uitspraak". -/
@[artikel "1:154" 2, artikel "1:182"]
def verzoekIngetrokken (intrekkingen : List Afgiftetijdstip) (uitspraak : Afgiftetijdstip) : Bool := intrekkingen.any (·.voor uitspraak)

/-- Art. 1:151 en 1:154: is er grond voor de scheiding? Bij een gemeenschappelijk verzoek beslist het oordeel van de echtgenoten, niet dat van de rechter. -/
@[artikel "1:151", artikel "1:154" 1, artikel "1:154" 2]
def Verzoekwijze.gegrond (w : Verzoekwijze) (uitspraak : Afgiftetijdstip) : Bool := match w with
  | .eenzijdig ontwricht _ _ => ontwricht
  | .gemeenschappelijk oordeel intrekkingen => oordeel && !verzoekIngetrokken intrekkingen uitspraak

/-- Een verzoek tot echtscheiding. -/
@[artikel "1:150"]
structure Scheidingsverzoek where
  wijze : Verzoekwijze
  /-- Zij zijn al van tafel en bed gescheiden; dan kan alleen ontbinding (art. 1:179 en 1:181). -/
  alTafelEnBedGescheiden : Bool := false
  uitspraak : Afgiftetijdstip
  deriving DecidableEq, Repr

/-- Art. 1:150, 1:151, 1:153 en 1:154: wat beslist de rechter? -/
@[artikel "1:150", artikel "1:151", artikel "1:153" 1, artikel "1:153" 2, artikel "1:154" 1, artikel "1:154" 2]
def Scheidingsverzoek.beslissing (v : Scheidingsverzoek) : Verzoekbeslissing :=
  if v.alTafelEnBedGescheiden || !v.wijze.gegrond v.uitspraak then .afwijzen
  else match v.wijze with
    | .eenzijdig _ (some verweer) teWijten => if verweer.houdtTegen teWijten then .eerstVoorziening else .toewijzen
    | _ => .toewijzen

/-- Wordt de echtscheiding uitgesproken? -/
@[artikel "1:150", artikel "1:151", artikel "1:154" 1]
def Scheidingsverzoek.toewijzen (v : Scheidingsverzoek) : Bool := v.beslissing == .toewijzen

/-- **Schuld houdt een scheiding niet tegen**: zij telt alleen bij het pensioenverweer, en daar in het voordeel van wie wil scheiden. Zonder duurzame ontwrichting helpt de schuld van de ander niet. -/
theorem art1_153_schuld (o : Bool) (p : Option Pensioenverweer) (t : Bool) (u : Afgiftetijdstip) :
    ({ wijze := .eenzijdig o p true, uitspraak := u } : Scheidingsverzoek).toewijzen = o ∧
      (({ wijze := .eenzijdig o p t, uitspraak := u } : Scheidingsverzoek).toewijzen = true → ({ wijze := .eenzijdig o p true, uitspraak := u } : Scheidingsverzoek).toewijzen = true) := by
  have h : ({ wijze := .eenzijdig o p true, uitspraak := u } : Scheidingsverzoek).toewijzen = o := by
    cases o <;> cases p <;> simp [Scheidingsverzoek.toewijzen, Scheidingsverzoek.beslissing, Verzoekwijze.gegrond, Pensioenverweer.houdtTegen]
  refine ⟨h, fun k => h.trans ?_⟩
  cases o
  · simp [Scheidingsverzoek.toewijzen, Scheidingsverzoek.beslissing, Verzoekwijze.gegrond] at k
  · rfl

/-- **Daalt het nabestaandenpensioen met driekwart, dan moet er eerst een regeling komen die voor beiden billijk is**, en de rechter kan daar een termijn voor stellen. Een onbillijke regeling is niet genoeg. Daalt het een beetje, verweert de ander zich
niet of kan hij zelf voorzieningen treffen, dan wordt de scheiding meteen uitgesproken. -/
theorem art1_153_pensioen (u : Afgiftetijdstip) (g : Bool) :
    let b (p : Pensioenverweer) := ({ wijze := .eenzijdig true (some p) false, uitspraak := u } : Scheidingsverzoek).beslissing
    let p : Pensioenverweer := { vooruitzicht := .inErnstigeMateMinder }
    b p = .eerstVoorziening ∧ (b p).termijnMogelijk = true ∧ b { p with vooruitzicht := .gaatTeloor } = .eerstVoorziening ∧ b { p with voorziening := some false } = .eerstVoorziening ∧ b { p with voorziening := some true } = .toewijzen ∧
      b { p with vooruitzicht := .nietErnstigMinder, gevoerd := g } = .toewijzen ∧ b { p with vooruitzicht := .blijft } = .toewijzen ∧ b { p with gevoerd := false } = .toewijzen ∧ b { p with kanZelfVoorzien := true } = .toewijzen ∧
      Verzoekbeslissing.toewijzen.termijnMogelijk = false := by cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Samen scheiden om belasting te besparen kan niet**: beiden moeten vinden dat het huwelijk duurzaam ontwricht is. Bedenkt een van hen zich een minuut voor de uitspraak, dan gaat de scheiding niet door; daarna is het te laat. -/
theorem art1_154_samen :
    let v (oordeel : Bool) (i : List Afgiftetijdstip) := ({ wijze := .gemeenschappelijk oordeel i, uitspraak := ⟨100, 600⟩ } : Scheidingsverzoek).toewijzen
    v true [] = true ∧ v false [] = false ∧ v true [⟨100, 599⟩] = false ∧ v true [⟨100, 600⟩] = true ∧ v true [⟨101, 0⟩] = true ∧ v true [⟨101, 0⟩, ⟨50, 700⟩] = false := by decide

/-- Art. 1:155: pensioen dat tussen huwelijk en scheiding is opgebouwd wordt verevend, tenzij beiden dat volgens de Wet verevening pensioenrechten bij scheiding hebben uitgesloten. Hoeveel, zegt die wet. -/
@[artikel "1:155"]
def art1_155_verevening (opgebouwdTijdensHuwelijk uitgeslotenVolgensWet : Bool) : Bool := opgebouwdTijdensHuwelijk && !uitgeslotenVolgensWet

/-- **Pensioen van voor het huwelijk wordt nooit verevend, en wat tijdens het huwelijk is opgebouwd wel**, zolang zij het niet volgens de wet hebben uitgesloten. -/
theorem art1_155_tijdensHuwelijk (u : Bool) : art1_155_verevening false u = false ∧ art1_155_verevening true false = true ∧ art1_155_verevening true true = false := by cases u <;> decide

vereist WetVereveningPensioenrechtenBijScheiding voor art1_155_verevening omdat "art. 1:155: het recht op verevening en de uitsluiting"

/-! ## Totstandkoming (art. 1:163, 1:166, 1:173 en 1:183) -/

/-- Wat de rechter uitsprak. -/
@[artikel "1:80e" 2, artikel "1:163" 1, artikel "1:173" 1, artikel "1:183" 1]
inductive Scheidingssoort where
  | echtscheiding
  /-- Ontbinding van een geregistreerd partnerschap door de rechter. -/
  | ontbindingPartnerschap
  | tafelEnBed
  | ontbindingNaTafelEnBed
  deriving DecidableEq, Repr

/-- Waarin een beschikking wordt ingeschreven. -/
@[artikel "1:163" 1, artikel "1:173" 1]
inductive Scheidingsregister where
  | burgerlijkeStand
  /-- Het huwelijksgoederenregister van art. 1:116. -/
  | huwelijksgoederen
  deriving DecidableEq, Repr

/-- Art. 1:80e lid 2, 1:163 lid 1, 1:173 lid 1 en 1:183 lid 1: in welk register moet de beschikking staan? -/
@[artikel "1:80e" 2, artikel "1:163" 1, artikel "1:173" 1, artikel "1:183" 1]
def Scheidingssoort.register : Scheidingssoort → Scheidingsregister
  | .tafelEnBed => .huwelijksgoederen
  | _ => .burgerlijkeStand

/-- Een beschikking die moet worden ingeschreven. -/
@[artikel "1:163" 1, artikel "1:163" 2, artikel "1:163" 3, artikel "1:173" 1, artikel "1:173" 2, artikel "1:173" 3, artikel "1:80e" 2]
structure Scheidingsbeschikking where
  soort : Scheidingssoort
  krachtVanGewijsde : Dag
  /-- De dag waarop om inschrijving is verzocht. -/
  verzoekInschrijving : Option Dag
  /-- Lid 2: het verzoek is gedaan door partijen "of van één van hen". -/
  verzoekVanPartij : Bool := true
  ingeschreven : Option (Scheidingsregister × Dag)
  deriving DecidableEq, Repr

/-- Art. 1:163 lid 2 en 3: heeft een partij de inschrijving verzocht "uiterlijk zes maanden na de dag waarop de beschikking in kracht van gewijsde is gegaan"? De inschrijving zelf mag later zijn. -/
@[artikel "1:163" 2, artikel "1:163" 3, artikel "1:173" 2, artikel "1:173" 3, artikel "1:183" 2, artikel "1:80e" 2]
def Scheidingsbeschikking.tijdigVerzocht (b : Scheidingsbeschikking) : Bool :=
  b.verzoekVanPartij && b.verzoekInschrijving.any (fun d => decide (d ≤ Kalender.maandenLater b.krachtVanGewijsde 6))

/-- Art. 1:163, 1:173, 1:183 en 1:80e lid 2: wanneer komt de scheiding tot stand? Door inschrijving in het goede register, op een tijdig verzoek. -/
@[artikel "1:163" 1, artikel "1:163" 3, artikel "1:173" 1, artikel "1:173" 3, artikel "1:183" 1, artikel "1:183" 2, artikel "1:80e" 2]
def Scheidingsbeschikking.totStand (b : Scheidingsbeschikking) : Option Dag :=
  if b.tijdigVerzocht then (b.ingeschreven.filter fun i => i.1 == b.soort.register && b.verzoekInschrijving.all (· ≤ i.2)).map (·.2) else none

/-- Art. 1:163 lid 3: heeft de beschikking op deze dag "haar kracht" verloren? -/
@[artikel "1:163" 3, artikel "1:173" 3, artikel "1:183" 2, artikel "1:80e" 2]
def Scheidingsbeschikking.vervallen (b : Scheidingsbeschikking) (op : Dag) : Bool := decide (Kalender.maandenLater b.krachtVanGewijsde 6 < op) && !b.tijdigVerzocht

/-- **Zonder tijdig verzoek geen scheiding, wat de rechter ook besliste.** Een beschikking die op 1 januari 2024 vaststaat: verzoeken kan tot en met 1 juli, en dan mag de inschrijving zelf een week later zijn. Op 2 juli heeft zij haar kracht verloren, en is
de gemeenschap geacht te zijn doorgelopen (art. 1:99 lid 3). -/
theorem art1_163_vergeten :
    let b (verzoek : Option Dag) (ingeschreven : Datum) : Scheidingsbeschikking :=
      { soort := .echtscheiding, krachtVanGewijsde := Datum.nr ⟨2024, 1, 1⟩, verzoekInschrijving := verzoek, ingeschreven := some (.burgerlijkeStand, ingeschreven.nr) }
    let juli (d : Nat) := Datum.nr ⟨2024, 7, d⟩
    (b (some (juli 1)) ⟨2024, 7, 8⟩).totStand = some (juli 8) ∧ (b (some (juli 2)) ⟨2024, 7, 8⟩).totStand = none ∧ (b none ⟨2024, 7, 8⟩).totStand = none ∧ (b (some (juli 1)) ⟨2024, 6, 30⟩).totStand = none ∧
      { b (some (juli 1)) ⟨2024, 7, 8⟩ with verzoekVanPartij := false }.totStand = none ∧ (b none ⟨2024, 7, 8⟩).vervallen (juli 1) = false ∧ (b none ⟨2024, 7, 8⟩).vervallen (juli 2) = true ∧
      (b (some (juli 1)) ⟨2024, 7, 8⟩).vervallen (juli 8) = false ∧ art1_99_lid3_doorgelopen ((b none ⟨2024, 7, 8⟩).vervallen (juli 2)) false = true := by decide +kernel

/-- **Een scheiding van tafel en bed staat in het huwelijksgoederenregister, een echtscheiding of ontbinding bij de burgerlijke stand**; in het verkeerde register komt zij niet tot stand. -/
theorem art1_163_173_register (s : Scheidingssoort) (r : Scheidingsregister) (d : Dag) (h : d ≤ Kalender.maandenLater d 6) :
    ({ soort := s, krachtVanGewijsde := d, verzoekInschrijving := some d, ingeschreven := some (r, d) } : Scheidingsbeschikking).totStand = (if s = .tafelEnBed ↔ r = .huwelijksgoederen then some d else none) := by
  cases s <;> cases r <;> simp [Scheidingsbeschikking.totStand, Scheidingsbeschikking.tijdigVerzocht, Scheidingssoort.register, Option.filter, h]

/-- Art. 1:164 en 1:174, en art. 1:164 met 1:80e lid 1: in welk geding de benadeling van de gemeenschap wordt vergoed. De schade is pas verschuldigd na de inschrijving; komt de scheiding niet tot stand, dan nooit. Bij de ontbinding na scheiding van tafel en
bed is er geen eigen regel. -/
@[artikel "1:164" 1, artikel "1:174" 1, artikel "1:80e" 1]
def Scheidingsbeschikking.benadelingsgeding (b : Scheidingsbeschikking) : Option Benadelingsgeding := match b.soort with
  | .echtscheiding | .ontbindingPartnerschap => some (.echtscheiding b.totStand)
  | .tafelEnBed => some (.tafelEnBed b.totStand)
  | .ontbindingNaTafelEnBed => none

/-- **Laat iedereen na de inschrijving te verzoeken, dan is er geen scheiding en hoeft ook wie het spaargeld verspilde op grond van art. 1:164 of 1:174 niets te vergoeden.** -/
theorem art1_164_vervallen (s : Scheidingsbeschikking) (b : Benadeling) (g : Benadelingsgeding) (h : s.tijdigVerzocht = false) (k : s.benadelingsgeding = some g) (op : Dag) : { b with geding := g }.vergoeding op = 0 := by
  have n : s.totStand = none := by simp [Scheidingsbeschikking.totStand, h]
  rcases s with ⟨soort, a, c, d, e⟩
  cases soort <;> simp [Scheidingsbeschikking.benadelingsgeding, n] at k <;> subst k <;> simp [Benadeling.vergoeding, Benadeling.gehouden]

/-- Art. 1:166 en 1:183 lid 2: trouwen gescheiden echtgenoten opnieuw met elkaar of laten zij een partnerschap registreren, dan "herleven alle gevolgen van het huwelijk", ook na een ontbinding na scheiding van tafel en bed. Een rechtshandeling uit de
tussentijd wordt naar haar eigen tijdstip beoordeeld. `some true`: de regels van tijdens het huwelijk. `none`: er is geen einde geweest, of het is een scheiding van tafel en bed; daarvoor staat de verzoening in art. 1:176. -/
@[artikel "1:166", artikel "1:183" 2, artikel "1:80f"]
def Scheidingsbeschikking.regelsNaNieuweBand (b : Scheidingsbeschikking) (metElkaar : Bool) (nieuw : Dag) (rechtshandelingOp : Option Dag) : Option Bool :=
  if b.soort == .tafelEnBed then none else b.totStand.map fun einde => regelsTijdensRelatie metElkaar einde nieuw rechtshandelingOp

/-- De verzoening van echtgenoten die van tafel en bed zijn gescheiden. -/
@[artikel "1:176" 1]
structure Verzoening where
  /-- Wie om de inschrijving verzochten. -/
  verzoekers : List Huwelijkspartner
  ingeschreven : Option (Scheidingsregister × Dag)
  deriving DecidableEq, Repr

/-- Art. 1:176 lid 1: wanneer eindigt de scheiding van tafel en bed? "Op het tijdstip dat zij op hun eensluidend verzoek in het huwelijksgoederenregister [...] hebben doen inschrijven dat de scheiding heeft opgehouden te bestaan", niet als zij weer gaan
samenwonen. -/
@[artikel "1:176" 1]
def Verzoening.eindigtOp (v : Verzoening) : Option Dag :=
  if v.verzoekers.contains .eerste && v.verzoekers.contains .tweede then (v.ingeschreven.filter (·.1 == .huwelijksgoederen)).map (·.2) else none

/-- Art. 1:176 lid 2: na de inschrijving van de verzoening herleven alle gevolgen, "alsof er geen scheiding van tafel en bed had plaatsgehad". Een rechtshandeling van daartussen wordt naar haar eigen tijdstip beoordeeld. -/
@[artikel "1:176" 2]
def Scheidingsbeschikking.regelsNaVerzoening (b : Scheidingsbeschikking) (v : Verzoening) (rechtshandelingOp : Option Dag) : Option Bool :=
  match b.soort, b.totStand, v.eindigtOp with
  | .tafelEnBed, some einde, some verzoend => some (regelsTijdensRelatie true einde verzoend rechtshandelingOp)
  | _, _, _ => none

/-- **Trouwen gescheiden echtgenoten opnieuw met elkaar, dan is het alsof zij altijd getrouwd bleven, ook na de omweg over tafel en bed**; een handeling uit de tussentijd blijft wat zij was. Trouwt een van beiden met een ander, dan herleeft er niets. -/
theorem art1_166_183_herleven (s : Scheidingssoort) (h : s ≠ .tafelEnBed) :
    let b : Scheidingsbeschikking := { soort := s, krachtVanGewijsde := Datum.nr ⟨2024, 1, 1⟩, verzoekInschrijving := some (Datum.nr ⟨2024, 1, 5⟩), ingeschreven := some (.burgerlijkeStand, Datum.nr ⟨2024, 1, 10⟩) }
    let nieuw := Datum.nr ⟨2025, 1, 10⟩
    b.regelsNaNieuweBand true nieuw none = some true ∧ b.regelsNaNieuweBand true nieuw (some (Datum.nr ⟨2024, 6, 1⟩)) = some false ∧ b.regelsNaNieuweBand true nieuw (some nieuw) = some true ∧
      b.regelsNaNieuweBand false nieuw none = some false ∧ { b with verzoekInschrijving := none }.regelsNaNieuweBand true nieuw none = none := by
  cases s <;> first | exact absurd rfl h | decide +kernel

/-- **Weer bij elkaar intrekken maakt geen einde aan de scheiding van tafel en bed**, en een verzoek van een van beiden ook niet: pas de inschrijving op verzoek van allebei, in het huwelijksgoederenregister. -/
theorem art1_176_verzoening :
    let b : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := Datum.nr ⟨2024, 1, 1⟩, verzoekInschrijving := some (Datum.nr ⟨2024, 1, 5⟩), ingeschreven := some (.huwelijksgoederen, Datum.nr ⟨2024, 1, 10⟩) }
    let op := Datum.nr ⟨2025, 1, 10⟩
    let v : Verzoening := { verzoekers := [.eerste, .tweede], ingeschreven := some (.huwelijksgoederen, op) }
    v.eindigtOp = some op ∧ { v with ingeschreven := none }.eindigtOp = none ∧ { v with verzoekers := [.tweede] }.eindigtOp = none ∧ { v with ingeschreven := some (.burgerlijkeStand, op) }.eindigtOp = none ∧
      b.regelsNaVerzoening v none = some true ∧ b.regelsNaVerzoening v (some (Datum.nr ⟨2024, 6, 1⟩)) = some false ∧ b.regelsNaVerzoening v (some op) = some true ∧ b.regelsNaVerzoening { v with ingeschreven := none } none = none ∧
      b.regelsNaNieuweBand true op none = none := by decide +kernel

/-! ## Het einde van het huwelijk (art. 1:149) -/

/-- Art. 1:149: hoe een huwelijk eindigt. -/
@[artikel "1:149"]
inductive Huwelijkseinde where
  | dood
  /-- b: door het nieuwe huwelijk of partnerschap van wie bij een vermiste achterbleef. -/
  | nieuweRelatieNaVermissing
  | echtscheiding
  | ontbindingNaTafelEnBed
  deriving DecidableEq, Repr

/-- Wat er in een huwelijk gebeurde. -/
@[artikel "1:149"]
structure Huwelijksverloop where
  /-- De dag waarop de eerste van beiden stierf. -/
  overleden : Option Dag := none
  /-- Een van hen was vermist. -/
  vermissing : Option Vermistepartner := none
  beschikkingen : List Scheidingsbeschikking := []
  deriving DecidableEq, Repr

/-- Art. 1:149 onder c en d: het einde dat deze beschikking geeft. Een scheiding van tafel en bed beëindigt het huwelijk niet. -/
@[artikel "1:149"]
def Scheidingsbeschikking.huwelijkseinde (b : Scheidingsbeschikking) : Option (Huwelijkseinde × Dag) := match b.soort with
  | .echtscheiding => b.totStand.map (.echtscheiding, ·)
  | .ontbindingNaTafelEnBed => b.totStand.map (.ontbindingNaTafelEnBed, ·)
  | .tafelEnBed | .ontbindingPartnerschap => none

/-- Art. 1:149: hoe en wanneer eindigde het huwelijk? Door wat het eerst gebeurde. Sterft de vermiste op de dag van de nieuwe band, dan is het die band: hij was "nog in leven [...] op de dag waarop" die werd aangegaan. Onder b geldt alleen als de
vermissing of het overlijden was vastgesteld en de vermiste nog leefde toen de achterblijver een nieuwe band aanging. -/
@[artikel "1:149"]
def Huwelijksverloop.einde (v : Huwelijksverloop) : Option (Huwelijkseinde × Dag) :=
  (((v.vermissing.bind (·.eindeDoorNieuweBand)).map (Huwelijkseinde.nieuweRelatieNaVermissing, ·)).toList ++ (v.overleden.map (Huwelijkseinde.dood, ·)).toList ++
      ((v.vermissing.bind (·.overleden)).map (Huwelijkseinde.dood, ·)).toList ++ v.beschikkingen.filterMap (·.huwelijkseinde)).foldl
    (fun eerste nu => match eerste with | none => some nu | some e => if nu.2 < e.2 then some nu else some e) none

/-- **Trouwt iemand opnieuw nadat zijn vermiste vrouw officieel vermist is verklaard, dan eindigt het eerste huwelijk door het tweede, als zij nog leeft.** Bleek zij al eerder gestorven, dan was het door haar dood geëindigd. Een scheiding van tafel en bed
beëindigt het huwelijk niet, de ontbinding daarna wel; sterft een van beiden eerder dan de inschrijving, dan is het de dood. -/
theorem art1_149_einde :
    let vermist (overleden : Option Dag) : Huwelijksverloop := { vermissing := some { vastgesteld := some 100, overleden := overleden, nieuweBand := some 200 } }
    let b (s : Scheidingssoort) (r : Scheidingsregister) (d : Dag) : Scheidingsbeschikking := { soort := s, krachtVanGewijsde := d, verzoekInschrijving := some d, ingeschreven := some (r, d) }
    let bed := b .tafelEnBed .huwelijksgoederen 738000
    let ontbonden := b .ontbindingNaTafelEnBed .burgerlijkeStand 739500
    (vermist none).einde = some (.nieuweRelatieNaVermissing, 200) ∧ (vermist (some 150)).einde = some (.dood, 150) ∧ (vermist (some 250)).einde = some (.nieuweRelatieNaVermissing, 200) ∧
      ({ vermissing := some { vastgesteld := none, nieuweBand := some 200 } } : Huwelijksverloop).einde = none ∧ ({ beschikkingen := [bed] } : Huwelijksverloop).einde = none ∧
      ({ beschikkingen := [bed, ontbonden] } : Huwelijksverloop).einde = some (.ontbindingNaTafelEnBed, 739500) ∧
      ({ beschikkingen := [b .echtscheiding .burgerlijkeStand 739500] } : Huwelijksverloop).einde = some (.echtscheiding, 739500) ∧
      ({ overleden := some 739000, beschikkingen := [bed, ontbonden] } : Huwelijksverloop).einde = some (.dood, 739000) := by decide +kernel

/-- **Een huwelijk met een vermiste eindigt net als een partnerschap met een vermiste** (art. 1:80c lid 1 onder a en b): op dezelfde dag, en door de nieuwe band als de vermiste toen nog leefde, ook als hij diezelfde dag stierf. -/
theorem art1_149_alsPartnerschap (v : Vermistepartner) :
    let huwelijk := ({ vermissing := some v } : Huwelijksverloop).einde
    huwelijk = (match v.eindeDoorNieuweBand with | some d => some (.nieuweRelatieNaVermissing, d) | none => v.overleden.map (.dood, ·)) ∧ huwelijk.map (·.2) = (art1_80c_eindeNaVermissing v).map (·.2) := by
  have h : ({ vermissing := some v } : Huwelijksverloop).einde = (match v.eindeDoorNieuweBand with | some d => some (.nieuweRelatieNaVermissing, d) | none => v.overleden.map (.dood, ·)) := by
    cases e : v.eindeDoorNieuweBand with
    | none => cases o : v.overleden <;> simp [Huwelijksverloop.einde, e, o]
    | some d =>
      cases o : v.overleden with
      | none => simp [Huwelijksverloop.einde, e, o]
      | some x =>
        have l : d ≤ x := by
          simp only [Vermistepartner.eindeDoorNieuweBand, Option.filter_eq_some_iff, o, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at e
          exact e.2.2
        simp [Huwelijksverloop.einde, e, o, Nat.not_lt.2 l]
  refine ⟨h, ?_⟩
  rw [h]
  simp only [art1_80c_eindeNaVermissing]
  cases v.eindeDoorNieuweBand <;> cases v.overleden <;> rfl

/-! ## Partneralimentatie (art. 1:156–1:160) -/

/-- Een verzoek om een uitkering tot levensonderhoud. -/
@[artikel "1:156" 1]
structure Uitkeringsverzoek where
  /-- Hij heeft "niet voldoende inkomsten tot zijn levensonderhoud". -/
  onvoldoendeInkomsten : Bool
  /-- Hij kan ze "zich in redelijkheid" verwerven. -/
  kanVerwerven : Bool
  /-- "op diens verzoek". -/
  zelfVerzocht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:156 lid 1: kan de rechter een uitkering toekennen? Hoeveel volgt uit art. 1:397. -/
@[artikel "1:156" 1]
def Uitkeringsverzoek.kanToekennen (u : Uitkeringsverzoek) : Bool := u.onvoldoendeInkomsten && !u.kanVerwerven && u.zelfVerzocht

/-- Art. 1:156 lid 2: de behoefte waarmee de rechter rekent. Hij "kan" meetellen wat nodig is om een voorziening te treffen voor als de betaler overlijdt, zoals de premie van een verzekering. -/
@[artikel "1:156" 2]
def art1_156_lid2_behoefte (levensonderhoud voorzieningBijOverlijden : Nat) (rechterHoudtRekening : Bool) : Nat := levensonderhoud + if rechterHoudtRekening then voorzieningBijOverlijden else 0

/-- **Wie redelijkerwijs kan werken, krijgt geen alimentatie, en de rechter geeft haar niet uit zichzelf.** De premie van een levensverzekering op de betaler kan hij in het bedrag meenemen. -/
theorem art1_156_wie (u : Uitkeringsverzoek) (p : Nat) :
    { u with kanVerwerven := true }.kanToekennen = false ∧ { u with zelfVerzocht := false }.kanToekennen = false ∧ { u with onvoldoendeInkomsten := false }.kanToekennen = false ∧
      ({ onvoldoendeInkomsten := true, kanVerwerven := false } : Uitkeringsverzoek).kanToekennen = true ∧ art1_156_lid2_behoefte 1000 p true = 1000 + p ∧ art1_156_lid2_behoefte 1000 p false = 1000 := by
  simp [Uitkeringsverzoek.kanToekennen, art1_156_lid2_behoefte]

/-- De gegevens voor de duur van de alimentatie. -/
@[artikel "1:157" 1, artikel "1:157" 2, artikel "1:157" 3, artikel "1:157" 4, artikel "1:169" 2, artikel "1:182"]
structure Alimentatieduur where
  huwelijk : Datum
  /-- Indiening van het verzoek: daarop wordt de duur van vijftien jaar gemeten (lid 2 en 3). -/
  verzoek : Datum
  /-- Lid 6: inschrijving van de beschikking; daar begint de termijn. Bij scheiding van tafel en bed die in het huwelijksgoederenregister (art. 1:169 lid 2). -/
  inschrijving : Datum
  /-- Tot welke dag de duur van het huwelijk telt, als de wet dat zegt: bij art. 1:169 lid 2 en 1:182 tot de inschrijving van de scheiding van tafel en bed. -/
  duurTot : Option Datum := none
  geborenGerechtigde : Datum
  /-- De dag waarop de gerechtigde de AOW-leeftijd bereikt (art. 7a Algemene Ouderdomswet). -/
  aowDatum : Datum
  /-- Lid 4: geboortedatum van het jongste kind uit het huwelijk. -/
  jongsteKind : Option Datum := none
  deriving DecidableEq, Repr

/-- "langer [...] dan vijftien jaren": meer dan precies vijftien jaar op de dag van het verzoek, of op de dag tot waar de duur volgens art. 1:169 lid 2 of 1:182 telt. -/
@[artikel "1:157" 2, artikel "1:157" 3, artikel "1:169" 2, artikel "1:182"]
def Alimentatieduur.langHuwelijk (a : Alimentatieduur) : Bool := decide ((a.huwelijk.plusJaren 15).nr < (a.duurTot.getD a.verzoek).nr)

/-- Lid 1: "een termijn die gelijk is aan de helft van de duur van het huwelijk met een maximum van vijf jaren". Voor lid 1 noemt de tekst geen einddatum. Gekozen lezing: de duur telt tot de inschrijving, want dan eindigt het huwelijk (art. 1:163), en
de helft wordt in dagen gerekend; een halve dag valt weg. Andere lezingen: tot het verzoek, of in hele maanden. Wie tien jaar was getrouwd, zit aan het maximum. -/
@[artikel "1:157" 1, artikel "1:157" 6]
def Alimentatieduur.lid1 (a : Alimentatieduur) : Dag :=
  let tot := a.duurTot.getD a.inschrijving
  let vijfJaar := (a.inschrijving.plusJaren 5).nr
  if (a.huwelijk.plusJaren 10).nr ≤ tot.nr then vijfJaar else min vijfJaar (a.inschrijving.nr + (tot.nr - a.huwelijk.nr) / 2)

/-- Lid 2: lang getrouwd en hoogstens tien jaar van de AOW-leeftijd: tot die leeftijd. De afstand wordt gemeten op de dag van het verzoek. -/
@[artikel "1:157" 2]
def Alimentatieduur.lid2 (a : Alimentatieduur) : Option Dag :=
  if a.langHuwelijk && decide (a.aowDatum.nr ≤ (a.verzoek.plusJaren 10).nr) then some a.aowDatum.nr else none

/-- Lid 3: lang getrouwd, geboren op of vóór 1 januari 1970 en meer dan tien jaar van de AOW-leeftijd: tien jaar. -/
@[artikel "1:157" 3]
def Alimentatieduur.lid3 (a : Alimentatieduur) : Option Dag :=
  if a.langHuwelijk && decide (a.geborenGerechtigde.nr ≤ Datum.nr ⟨1970, 1, 1⟩) && decide ((a.verzoek.plusJaren 10).nr < a.aowDatum.nr) then
    some (a.inschrijving.plusJaren 10).nr else none

/-- Lid 4: tot het jongste kind uit het huwelijk twaalf is. -/
@[artikel "1:157" 4]
def Alimentatieduur.lid4 (a : Alimentatieduur) : Option Dag := a.jongsteKind.map fun k => (k.plusJaren 12).nr

/-- **Art. 1:157: de dag waarop de alimentatie van rechtswege eindigt**, als de rechter geen termijn heeft bepaald: de langste van de vier (lid 5). -/
@[artikel "1:157" 1, artikel "1:157" 5, artikel "1:157" 6]
def Alimentatieduur.einde (a : Alimentatieduur) : Dag := max a.lid1 (max (a.lid2.getD 0) (max (a.lid3.getD 0) (a.lid4.getD 0)))

/-- **De helft van de huwelijksduur is het minste**: lid 2, 3 en 4 kunnen de alimentatie alleen langer laten duren, nooit korter. -/
theorem art1_157_nooitKorter (a : Alimentatieduur) : a.lid1 ≤ a.einde ∧ a.lid2.getD 0 ≤ a.einde ∧ a.lid3.getD 0 ≤ a.einde ∧ a.lid4.getD 0 ≤ a.einde := by
  have k (x y z w : Nat) : x ≤ max x (max y (max z w)) ∧ y ≤ max x (max y (max z w)) ∧ z ≤ max x (max y (max z w)) ∧ w ≤ max x (max y (max z w)) := by omega
  exact k a.lid1 (a.lid2.getD 0) (a.lid3.getD 0) (a.lid4.getD 0)

/-- **Eén dag huwelijk kan vijf jaar alimentatie schelen.** Geboren in 1965, op de dag af vijftien jaar getrouwd: vijf jaar. Eén dag later het verzoek indienen: tien jaar. -/
theorem art1_157_eenDag :
    let a : Alimentatieduur := { huwelijk := ⟨2005, 3, 1⟩, verzoek := ⟨2020, 3, 1⟩, inschrijving := ⟨2020, 9, 1⟩, geborenGerechtigde := ⟨1965, 6, 1⟩, aowDatum := ⟨2032, 9, 1⟩ }
    Kalender.datumVan a.einde = ⟨2025, 9, 1⟩ ∧ Kalender.datumVan { a with verzoek := ⟨2020, 3, 2⟩ }.einde = ⟨2030, 9, 1⟩ := by decide +kernel

/-- **Een pasgeboren kind telt zwaarder dan een kort huwelijk**: na één jaar huwelijk met een baby duurt de alimentatie twaalf jaar in plaats van een halfjaar. -/
theorem art1_157_babykind :
    let a : Alimentatieduur := { huwelijk := ⟨2023, 1, 1⟩, verzoek := ⟨2023, 10, 1⟩, inschrijving := ⟨2024, 1, 1⟩, geborenGerechtigde := ⟨1995, 1, 1⟩, aowDatum := ⟨2063, 1, 1⟩ }
    Kalender.datumVan a.einde = ⟨2024, 7, 1⟩ ∧ Kalender.datumVan { a with jongsteKind := some ⟨2024, 1, 1⟩ }.einde = ⟨2036, 1, 1⟩ := by decide +kernel

/-- **Na dertien maanden huwelijk duurt de alimentatie zes en een halve maand, niet zes**, en na een huwelijk van zeven weken bijna vier weken. Vanaf tien jaar huwelijk is het vijf jaar. -/
theorem art1_157_lid1_helft :
    let einde (tot : Datum) := Kalender.datumVan ({ huwelijk := ⟨2023, 1, 1⟩, verzoek := tot, inschrijving := tot, geborenGerechtigde := ⟨1995, 1, 1⟩, aowDatum := ⟨2063, 1, 1⟩ } : Alimentatieduur).einde
    einde ⟨2024, 2, 1⟩ = ⟨2024, 8, 17⟩ ∧ einde ⟨2023, 2, 20⟩ = ⟨2023, 3, 17⟩ ∧ einde ⟨2033, 1, 1⟩ = ⟨2038, 1, 1⟩ ∧ einde ⟨2035, 1, 1⟩ = ⟨2040, 1, 1⟩ := by decide +kernel

/-- **Precies tien jaar getrouwd geeft volle vijf jaar alimentatie**, ook als de helft van die tien jaar in dagen geteld een dag korter is. -/
theorem art1_157_lid1_tienJaar :
    let a : Alimentatieduur := { huwelijk := ⟨2009, 6, 1⟩, verzoek := ⟨2019, 1, 1⟩, inschrijving := ⟨2019, 6, 1⟩, geborenGerechtigde := ⟨1985, 1, 1⟩, aowDatum := ⟨2053, 1, 1⟩ }
    Kalender.datumVan a.einde = ⟨2024, 6, 1⟩ ∧ a.inschrijving.nr + (a.inschrijving.nr - a.huwelijk.nr) / 2 = Datum.nr ⟨2024, 5, 31⟩ := by decide +kernel

/-- **Voor wie lang getrouwd was, beslist één dag op de dag van het verzoek.** Is de AOW-leeftijd dan precies tien jaar weg, dan duurt de alimentatie tot die leeftijd (lid 2); is het een dag langer, dan tien jaar vanaf de inschrijving (lid 3). -/
theorem art1_157_lid2_lid3_grens :
    let a (aow : Datum) : Alimentatieduur := { huwelijk := ⟨2005, 3, 1⟩, verzoek := ⟨2021, 3, 1⟩, inschrijving := ⟨2021, 9, 1⟩, geborenGerechtigde := ⟨1964, 3, 1⟩, aowDatum := aow }
    (a ⟨2031, 3, 1⟩).lid3 = none ∧ Kalender.datumVan (a ⟨2031, 3, 1⟩).einde = ⟨2031, 3, 1⟩ ∧ (a ⟨2031, 3, 2⟩).lid2 = none ∧ Kalender.datumVan (a ⟨2031, 3, 2⟩).einde = ⟨2031, 9, 1⟩ := by decide +kernel

/-- **Wie op nieuwjaarsdag 1970 is geboren, krijgt na een lang huwelijk tien jaar alimentatie; wie een dag later is geboren, vijf.** -/
theorem art1_157_lid3_geboren :
    let einde (geboren : Datum) := Kalender.datumVan ({ huwelijk := ⟨2005, 3, 1⟩, verzoek := ⟨2021, 3, 1⟩, inschrijving := ⟨2021, 9, 1⟩, geborenGerechtigde := geboren, aowDatum := ⟨2037, 6, 1⟩ } : Alimentatieduur).einde
    einde ⟨1970, 1, 1⟩ = ⟨2031, 9, 1⟩ ∧ einde ⟨1970, 1, 2⟩ = ⟨2026, 9, 1⟩ := by decide +kernel

vereist AlgemeneOuderdomswet art "7a" voor Alimentatieduur.lid2 omdat "art. 1:157 lid 2: de AOW-leeftijd"
vereist AlgemeneOuderdomswet art "7a" voor Alimentatieduur.lid3 omdat "art. 1:157 lid 3: de AOW-leeftijd"

/-- Wat de rechter bij de uitkering vaststelt: "voorwaarden en [...] een termijn". Gekozen lezing: het een kan zonder het ander. Andere lezing: alleen allebei samen, want er staat "en". -/
@[artikel "1:156" 3]
structure Rechterstermijn where
  /-- `none`: hij stelt geen termijn, alleen voorwaarden. -/
  einde : Option Dag := none
  /-- De "voorwaarden" waaronder hij de uitkering toekent, zoals dat de gerechtigde zijn inkomen opgeeft. -/
  voorwaarden : List String := []
  /-- "op verzoek van een van de echtgenoten". -/
  verzochtDoorEchtgenoot : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:156 lid 3: welke voorwaarden aan de uitkering zijn verbonden: die van de rechter, als een van de echtgenoten daarom vroeg. -/
@[artikel "1:156" 3]
def Rechterstermijn.geldendeVoorwaarden (r : Rechterstermijn) : List String := if r.verzochtDoorEchtgenoot then r.voorwaarden else []

/-- Art. 1:156 lid 3: wanneer de alimentatie eindigt, met of zonder termijn van de rechter. Zijn termijn "kan niet tot gevolg hebben dat de uitkering later eindigt" dan volgens art. 1:157. -/
@[artikel "1:156" 3]
def art1_156_lid3_einde (a : Alimentatieduur) (rechter : Option Rechterstermijn) : Dag := match rechter with
  | some r => if r.verzochtDoorEchtgenoot then min (r.einde.getD a.einde) a.einde else a.einde
  | none => a.einde

/-- **De rechter kan de alimentatie korter maken, niet langer**, en alleen als een van beiden daarom vraagt. Met voorwaarden is het net zo: hij stelt ze niet uit zichzelf, en de uitkering duurt er niet langer
door. Stelt hij alleen voorwaarden, dan blijft het bij de termijn van de wet. -/
theorem art1_156_lid3_korter (a : Alimentatieduur) (r : Option Rechterstermijn) (d : Dag) (vs : List String) :
    art1_156_lid3_einde a r ≤ a.einde ∧ (d ≤ a.einde → art1_156_lid3_einde a (some { einde := d }) = d) ∧ art1_156_lid3_einde a (some { einde := d, verzochtDoorEchtgenoot := false }) = a.einde ∧
      ({ einde := d, voorwaarden := vs } : Rechterstermijn).geldendeVoorwaarden = vs ∧ ({ einde := d, voorwaarden := vs, verzochtDoorEchtgenoot := false } : Rechterstermijn).geldendeVoorwaarden = [] ∧
      art1_156_lid3_einde a (some { einde := d, voorwaarden := vs }) ≤ a.einde ∧ art1_156_lid3_einde a (some { voorwaarden := vs }) = a.einde := by
  refine ⟨?_, fun h => Nat.min_eq_left h, rfl, rfl, rfl, Nat.min_le_right .., Nat.min_self _⟩
  unfold art1_156_lid3_einde
  split
  · split
    · exact Nat.min_le_right ..
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Een verzoek om na het einde "alsnog een termijn" vast te stellen. -/
@[artikel "1:157" 7]
structure Alimentatieverlenging where
  /-- De dag waarop de uitkering eindigde. -/
  einde : Dag
  verzoek : Dag
  /-- Verzocht door wie recht heeft op de uitkering. -/
  doorGerechtigde : Bool := true
  /-- De beëindiging kan "naar maatstaven van redelijkheid en billijkheid niet [...] worden gevergd". -/
  nietTeVergen : Bool := true
  /-- De uitkering eindigde door de termijn van lid 1 tot en met 4, niet door een termijn die de rechter had bepaald; daarvoor is er art. 1:401 lid 2. -/
  doorWettelijkeTermijn : Bool := true
  /-- Bij een eerdere verlenging bepaalde de rechter dat verlenging "na ommekomst daarvan" niet mogelijk is. -/
  eerderUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:157 lid 7: kan de rechter verlengen? Het verzoek moet er zijn "voordat drie maanden sinds de beëindiging van de uitkering zijn verstreken": tot en met dezelfde datum drie maanden later, net als bij art. 1:401 lid 2. -/
@[artikel "1:157" 7]
def Alimentatieverlenging.toewijsbaar (v : Alimentatieverlenging) : Bool :=
  v.doorGerechtigde && v.nietTeVergen && v.doorWettelijkeTermijn && !v.eerderUitgesloten && decide (v.verzoek ≤ Kalender.maandenLater v.einde 3)

/-- **Eindigt de alimentatie op 1 september, dan kan tot en met 1 december om verlenging worden gevraagd.** Sloot de rechter bij de vorige verlenging een volgende uit, dan kan het niet meer. -/
theorem art1_157_lid7_drieMaanden :
    let v : Alimentatieverlenging := { einde := Datum.nr ⟨2024, 9, 1⟩, verzoek := Datum.nr ⟨2024, 12, 1⟩ }
    v.toewijsbaar = true ∧ { v with verzoek := Datum.nr ⟨2024, 12, 2⟩ }.toewijsbaar = false ∧ { v with eerderUitgesloten := true }.toewijsbaar = false ∧ { v with doorGerechtigde := false }.toewijsbaar = false ∧
      { v with nietTeVergen := false }.toewijsbaar = false ∧ { v with doorWettelijkeTermijn := false }.toewijsbaar = false := by decide +kernel

/-- Een overeenkomst over alimentatie. -/
@[artikel "1:158", artikel "1:159" 1, artikel "1:159" 2, artikel "1:159" 3]
structure Alimentatieovereenkomst where
  /-- "of, en zo ja tot welk bedrag": `none`: geen uitkering. -/
  uitkering : Option Nat
  /-- Zonder termijn geldt art. 1:157 lid 1–5 en 7. -/
  termijn : Option Dag := none
  /-- Art. 1:159 lid 1: bedongen dat de rechter haar niet wijzigt "op grond van een wijziging van omstandigheden". -/
  nietWijzigingsbeding : Bool := false
  bedingSchriftelijk : Bool := true
  gesloten : Dag
  /-- De dag waarop het verzoek tot echtscheiding is ingediend, van een van hen of gemeenschappelijk; `none`: nog niet. -/
  verzoekScheiding : Option Dag
  /-- Zij beëindigen een geregistreerd partnerschap met wederzijds goedvinden, zonder rechter (art. 1:80c lid 1 onder c). -/
  zonderRechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:158: wanneer eindigt de afgesproken uitkering? `none`: er is geen uitkering. Zonder termijn gelden art. 1:157 lid 1 tot en met 5. Lid 6, over het begin, wordt niet genoemd. Gekozen lezing: ook hier begint de termijn bij de inschrijving, want de
overeenkomst gaat over een uitkering "na de echtscheiding". Andere lezing: hij begint als de eerste betaling is verschuldigd. -/
@[artikel "1:158"]
def Alimentatieovereenkomst.einde (o : Alimentatieovereenkomst) (a : Alimentatieduur) : Option Dag := o.uitkering.map fun _ => o.termijn.getD a.einde

/-- Art. 1:158 met 1:157 lid 7: kan de rechter de afgesproken uitkering na het einde verlengen? Alleen als "in de overeenkomst geen termijn is opgenomen". -/
@[artikel "1:158", artikel "1:157" 7]
def Alimentatieovereenkomst.verlengbaar (o : Alimentatieovereenkomst) (a : Alimentatieduur) (v : Alimentatieverlenging) : Bool :=
  o.termijn.isNone && (o.einde a).any fun e => { v with einde := e }.toewijsbaar

/-- **Spreken zij geen einddatum af, dan geldt de wettelijke duur, met de kans op verlenging; spreken zij er wel een af, dan geldt die, ook als hij korter is.** Zij kunnen ook afspreken dat er niets wordt betaald. -/
theorem art1_158_termijn (o : Alimentatieovereenkomst) (a : Alimentatieduur) (v : Alimentatieverlenging) (b d : Nat) :
    { o with uitkering := some b, termijn := none }.einde a = some a.einde ∧ { o with uitkering := some b, termijn := some d }.einde a = some d ∧ { o with uitkering := none }.einde a = none ∧
      { o with uitkering := some b, termijn := none }.verlengbaar a v = { v with einde := a.einde }.toewijsbaar ∧ { o with termijn := some d }.verlengbaar a v = false ∧ { o with uitkering := none }.verlengbaar a v = false := by
  simp [Alimentatieovereenkomst.einde, Alimentatieovereenkomst.verlengbaar]

/-- Art. 1:159 lid 1 en 2: geldt het beding op deze dag? Het "kan slechts schriftelijk worden gemaakt". Is de overeenkomst gesloten vóór het verzoek tot echtscheiding, dan vervalt het, "tenzij dit binnen drie maanden na de overeenkomst is ingediend". Voor
partners die zonder rechter uit elkaar gaan, geldt lid 2 niet: art. 1:80d lid 2 noemt van art. 1:159 alleen het "eerste en derde lid". -/
@[artikel "1:159" 1, artikel "1:159" 2, artikel "1:80d" 2]
def Alimentatieovereenkomst.bedingGeldt (o : Alimentatieovereenkomst) (op : Dag) : Bool :=
  o.nietWijzigingsbeding && o.bedingSchriftelijk && (!lidGeldt (art1_80de_vanToepassing (!o.zonderRechter)) "1:159" 2 || decide (o.verzoekScheiding.getD op ≤ Kalender.maandenLater o.gesloten 3))

/-- Waarom een partij wijziging van de overeenkomst vraagt. -/
@[artikel "1:159" 1, artikel "1:159" 3]
structure Wijzigingsgronden where
  gewijzigdeOmstandigheden : Bool := false
  /-- Lid 3: "een zo ingrijpende wijziging van omstandigheden, dat de verzoeker naar maatstaven van redelijkheid en billijkheid niet langer aan het beding mag worden gehouden". -/
  zoIngrijpend : Bool := false
  /-- Art. 1:401 lid 5: aangegaan met grove miskenning van de wettelijke maatstaven. Dat is geen wijziging van omstandigheden, dus het beding sluit haar niet uit. -/
  groveMiskenning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:159 lid 1 en 3: kan de rechter de overeenkomst wijzigen? Een geldig beding sluit alleen wijziging "op grond van een wijziging van omstandigheden" uit, behalve als die zeer ingrijpend is. -/
@[artikel "1:159" 1, artikel "1:159" 3]
def Alimentatieovereenkomst.wijzigen (o : Alimentatieovereenkomst) (g : Wijzigingsgronden) (op : Dag) : Bool :=
  g.groveMiskenning || g.zoIngrijpend || (g.gewijzigdeOmstandigheden && !o.bedingGeldt op)

/-- **Een beding dat de alimentatie vastlegt, helpt niet tegen een ramp of tegen een overeenkomst die de wettelijke maatstaven grof miskende.** Mondeling telt het niet, en het vervalt als het verzoek om te scheiden pas na drie maanden komt. Is er na drie
maanden nog geen verzoek, dan is het ook vervallen, behalve bij partners die zonder rechter uit elkaar gaan: bij hen komt er nooit een verzoek. -/
theorem art1_159_beding :
    let gesloten := Datum.nr ⟨2024, 1, 10⟩
    let o (verzoek : Option Dag) : Alimentatieovereenkomst := { uitkering := some 1000, nietWijzigingsbeding := true, gesloten := gesloten, verzoekScheiding := verzoek }
    let op := Datum.nr ⟨2025, 1, 1⟩
    let minderInkomen : Wijzigingsgronden := { gewijzigdeOmstandigheden := true }
    (o (some (Datum.nr ⟨2024, 4, 10⟩))).wijzigen minderInkomen op = false ∧ (o (some (Datum.nr ⟨2024, 4, 11⟩))).wijzigen minderInkomen op = true ∧ (o (some (Datum.nr ⟨2023, 12, 1⟩))).wijzigen minderInkomen op = false ∧
      (o none).bedingGeldt (Datum.nr ⟨2024, 4, 10⟩) = true ∧ (o none).bedingGeldt op = false ∧ { o (some gesloten) with bedingSchriftelijk := false }.wijzigen minderInkomen op = true ∧
      (o (some gesloten)).wijzigen { gewijzigdeOmstandigheden := true, zoIngrijpend := true } op = true ∧ (o (some gesloten)).wijzigen { groveMiskenning := true } op = true ∧ (o (some gesloten)).wijzigen {} op = false ∧
      { o none with zonderRechter := true }.wijzigen minderInkomen op = false ∧ { o none with zonderRechter := true, bedingSchriftelijk := false }.wijzigen minderInkomen op = true := by
  decide +kernel

/-- Art. 1:159a: tegen de gemeente die bijstand verhaalt helpt zo'n overeenkomst niet. -/
@[artikel "1:159a"]
def art1_159a_werktTegenGemeente (_o : Alimentatieovereenkomst) : Bool := false

/-- **Met een geldig beding kan de betaler geen verlaging krijgen omdat zijn inkomen daalde, maar de gemeente is er niet aan gebonden** als zij bijstand verhaalt. -/
theorem art1_159a_alleenTussenPartijen (o : Alimentatieovereenkomst) (op : Dag) (h : o.bedingGeldt op = true) :
    o.wijzigen { gewijzigdeOmstandigheden := true } op = false ∧ art1_159a_werktTegenGemeente o = false := by
  simp [Alimentatieovereenkomst.wijzigen, h, art1_159a_werktTegenGemeente]

vereist Participatiewet voor art1_159a_werktTegenGemeente omdat "art. 1:159a: verhaal van bijstand (paragraaf 6.5)"

/-- Wat de alimentatiegerechtigde daarna doet. -/
@[artikel "1:160"]
inductive NieuweRelatie where
  | geen
  | trouwt
  | geregistreerdPartnerschap
  /-- Samenleven met een ander "als waren zij gehuwd of als hadden zij hun partnerschap laten registreren". -/
  | samenlevenAlsGehuwd
  /-- Een relatie zonder gezamenlijke huishouding en wederzijdse verzorging. -/
  | andereRelatie
  deriving DecidableEq, Repr

/-- Art. 1:160: de plicht eindigt; ook als de nieuwe relatie later stopt, want de tekst laat haar niet herleven. -/
@[artikel "1:160"]
def NieuweRelatie.eindigtAlimentatie : NieuweRelatie → Bool
  | .trouwt | .geregistreerdPartnerschap | .samenlevenAlsGehuwd => true
  | _ => false

/-! ## Voortgezet gebruik van de woning (art. 1:165 en 1:175) -/

/-- Van wie de woning is. -/
@[artikel "1:165" 1, artikel "1:175" 1]
inductive Woningrecht where
  | vanDeAnder
  | vanBeiden
  /-- De woning komt de ander "ten gebruike" toe, zoals bij huur. -/
  | tenGebruikeBijDeAnder
  /-- Van hemzelf, of van een buitenstaander zonder recht van de ander. -/
  | nietVanDeAnder
  deriving DecidableEq, Repr

/-- Wat de ander zonder hem wil doen gelden, en de rechtbank die lid 2 opzij kan zetten (lid 3). -/
@[artikel "1:165" 2, artikel "1:165" 3, artikel "1:175" 2, artikel "1:175" 3]
structure Handelingvandeander where
  /-- De dag van de rechtshandeling, zoals een verkoop of opzegging van de huur. -/
  op : Dag
  toestemmingBewoner : Bool := false
  /-- De bewoner "weigert [...] zijn toestemming of is [...] niet in staat zijn wil te verklaren". -/
  weigertOfKanNiet : Bool := true
  /-- De rechtbank bepaalde "op verzoek van de andere [...] echtgenoot" dat lid 2 buiten toepassing blijft. -/
  lid2BuitenToepassing : Bool := false
  /-- Dat was de rechtbank "die in eerste aanleg over het verzoek [...] heeft beslist". -/
  doorScheidingsrechter : Bool := true
  deriving DecidableEq, Repr

/-- Iemand die in de woning wil blijven na echtscheiding (art. 1:165) of scheiding van tafel en bed (art. 1:175). -/
@[artikel "1:165" 1, artikel "1:175" 1]
structure VoortgezetGebruik where
  /-- De rechter bepaalde het "op verzoek van een echtgenoot", bij de beschikking of later. -/
  toegekend : Bool := true
  bewoondeBijInschrijving : Bool := true
  woning : Woningrecht
  /-- De dag waarop de beschikking is ingeschreven. -/
  ingeschreven : Dag
  /-- De "redelijke vergoeding" per maand. -/
  vergoeding : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 1:165 lid 1 en 1:175 lid 1: mag hij op deze dag blijven wonen? "Gedurende zes maanden na de inschrijving", dus tot en met dezelfde datum zes maanden later. -/
@[artikel "1:165" 1, artikel "1:175" 1]
def VoortgezetGebruik.magBlijven (v : VoortgezetGebruik) (op : Dag) : Bool :=
  v.toegekend && v.bewoondeBijInschrijving && v.woning != .nietVanDeAnder && decide (v.ingeschreven ≤ op) && decide (op ≤ Kalender.maandenLater v.ingeschreven 6)

/-- Wat hij wil gebruiken. -/
@[artikel "1:165" 1, artikel "1:175" 1]
inductive Gebruikszaak where
  | woning
  /-- "de bij de woning en tot de inboedel daarvan behorende zaken". -/
  | bijWoningOfInboedel
  /-- Iets anders van de ander, zoals zijn auto. -/
  | andereZaak
  deriving DecidableEq, Repr

/-- Art. 1:165 lid 1 en 1:175 lid 1: mag hij dit blijven gebruiken? -/
@[artikel "1:165" 1, artikel "1:175" 1]
def VoortgezetGebruik.magGebruiken (v : VoortgezetGebruik) (z : Gebruikszaak) (op : Dag) : Bool := v.magBlijven op && z != .andereZaak

/-- Art. 1:165 lid 1 en 1:175 lid 1: wat hij de ander op deze dag per maand verschuldigd is: een redelijke vergoeding, zolang hij blijft. -/
@[artikel "1:165" 1, artikel "1:175" 1]
def VoortgezetGebruik.verschuldigd (v : VoortgezetGebruik) (op : Dag) : Nat := if v.magBlijven op then v.vergoeding else 0

/-- Art. 1:165 lid 3 en 1:175 lid 3: heeft de rechtbank lid 2 buiten toepassing gelaten? -/
@[artikel "1:165" 3, artikel "1:175" 3]
def Handelingvandeander.lid2Opzij (h : Handelingvandeander) : Bool := h.weigertOfKanNiet && h.lid2BuitenToepassing && h.doorScheidingsrechter

/-- Art. 1:165 lid 2 en 1:175 lid 2: kan de rechtshandeling van de ander tegen het gebruik worden ingeroepen? Niet als zij "in dat tijdvak zonder zijn toestemming" is verricht, tenzij de rechtbank dat lid opzij zette. -/
@[artikel "1:165" 2, artikel "1:165" 3, artikel "1:175" 2, artikel "1:175" 3]
def VoortgezetGebruik.tegenwerpbaar (v : VoortgezetGebruik) (h : Handelingvandeander) : Bool := !v.magBlijven h.op || h.toestemmingBewoner || h.lid2Opzij

/-- **Wie bij de scheiding in het huurhuis van zijn ex woont, kan daar nog zes maanden blijven, met de meubels maar zonder de auto, en betaalt daarvoor.** Ingeschreven op 10 januari 2024: van die dag tot en met 10 juli. -/
theorem art1_165_zesMaanden :
    let v : VoortgezetGebruik := { woning := .tenGebruikeBijDeAnder, ingeschreven := Datum.nr ⟨2024, 1, 10⟩, vergoeding := 500 }
    let juli (d : Nat) := Datum.nr ⟨2024, 7, d⟩
    v.magBlijven (juli 10) = true ∧ v.magBlijven (juli 11) = false ∧ v.magBlijven (Datum.nr ⟨2024, 1, 9⟩) = false ∧ v.magBlijven v.ingeschreven = true ∧ ([.woning, .bijWoningOfInboedel, .andereZaak] : List Gebruikszaak).map (v.magGebruiken · (juli 1)) = [true, true, false] ∧
      v.verschuldigd (juli 10) = 500 ∧ v.verschuldigd (juli 11) = 0 ∧ { v with woning := .vanDeAnder }.magBlijven (juli 10) = true ∧ { v with woning := .vanBeiden }.magBlijven (juli 10) = true ∧
      { v with woning := .nietVanDeAnder }.magBlijven (juli 10) = false ∧ { v with toegekend := false }.magBlijven (juli 1) = false ∧ { v with bewoondeBijInschrijving := false }.magBlijven (juli 1) = false := by decide +kernel

/-- **Zegt de ex in die tijd de huur op of verkoopt hij het huis, dan hoeft de bewoner er niet uit**, tenzij hij toestemde of de rechtbank van de scheiding anders bepaalt omdat hij weigert of zijn wil niet kan verklaren. Na het halfjaar is hij niet meer
beschermd. -/
theorem art1_165_lid2_verkoop (v : VoortgezetGebruik) (d e : Dag) (h : v.magBlijven d = true) (k : v.magBlijven e = false) :
    v.tegenwerpbaar { op := d } = false ∧ v.tegenwerpbaar { op := d, toestemmingBewoner := true } = true ∧ v.tegenwerpbaar { op := d, lid2BuitenToepassing := true } = true ∧
      v.tegenwerpbaar { op := d, lid2BuitenToepassing := true, doorScheidingsrechter := false } = false ∧ v.tegenwerpbaar { op := d, lid2BuitenToepassing := true, weigertOfKanNiet := false } = false ∧ v.tegenwerpbaar { op := e } = true := by
  simp [VoortgezetGebruik.tegenwerpbaar, Handelingvandeander.lid2Opzij, h, k]

/-! ## Scheiding van tafel en bed (art. 1:169–1:183) -/

/-- Welke bepalingen over echtscheiding gelden. Voor een echtscheiding alle van art. 1:150 tot en met 1:166. Voor de ontbinding van een partnerschap door de rechter die van art. 1:80e lid 1, en van art. 1:163 het derde lid (art. 1:80e lid 2). Voor
een scheiding van tafel en bed art. 1:151 en 1:154 tot en met 1:159a (art. 1:169 lid 2). Voor de ontbinding daarna
art. 1:154 lid 2 en 1:156 tot en met 1:160 (art. 1:182), en art. 1:163 lid 2 en 3 en 1:166 (art. 1:183 lid 2). -/
@[artikel "1:80e" 1, artikel "1:80e" 2, artikel "1:169" 2, artikel "1:182", artikel "1:183" 2]
def Scheidingssoort.vanToepassing : Scheidingssoort → List Toepasselijk
  | .echtscheiding => ["1:150", "1:151", "1:153", "1:154", "1:155", "1:156", "1:157", "1:158", "1:159", "1:159a", "1:160", "1:163", "1:164", "1:165", "1:166"].map ({ artikel := · })
  | .ontbindingPartnerschap => art1_80de_vanToepassing true ++ [{ artikel := "1:163", leden := [3] }]
  | .tafelEnBed => ["1:151", "1:154", "1:155", "1:156", "1:157", "1:158", "1:159", "1:159a"].map ({ artikel := · })
  | .ontbindingNaTafelEnBed => { artikel := "1:154", leden := [2] } :: { artikel := "1:163", leden := [2, 3] } :: ["1:156", "1:157", "1:158", "1:159", "1:159a", "1:160", "1:166"].map ({ artikel := · })

/-- **Van art. 1:163 gelden bij een echtscheiding alle leden, bij een ontbinding na scheiding van tafel en bed de laatste twee en bij een partnerschap alleen het derde**; voor de rest hebben die een eigen regel. Art. 1:166 geldt niet voor een partnerschap,
want daarvoor is er art. 1:80f. Wat voor een partnerschap geldt, geldt ook voor een echtscheiding. -/
theorem art1_163_166_verwijzing :
    let geldt (s : Scheidingssoort) := [1, 2, 3].map (lidGeldt s.vanToepassing "1:163" ·)
    geldt .echtscheiding = [true, true, true] ∧ geldt .ontbindingNaTafelEnBed = [false, true, true] ∧ geldt .ontbindingPartnerschap = [false, false, true] ∧ geldt .tafelEnBed = [false, false, false] ∧
      ([.echtscheiding, .ontbindingPartnerschap, .tafelEnBed, .ontbindingNaTafelEnBed] : List Scheidingssoort).map (fun s => lidGeldt s.vanToepassing "1:166") = [true, false, false, true] ∧
      Scheidingssoort.ontbindingPartnerschap.vanToepassing.all (fun t => lidGeldt Scheidingssoort.echtscheiding.vanToepassing t.artikel) = true ∧ lidGeldt Scheidingssoort.echtscheiding.vanToepassing "1:150" = true := by decide +kernel

/-- **Ontbindt de rechter een partnerschap, dan gelden ook de alimentatie van art. 1:156, de verlenging van art. 1:157 lid 7 en het voortgezet gebruik van de woning**, anders dan bij een einde met wederzijds goedvinden. Van art. 1:154 geldt na een
scheiding van tafel en bed alleen het intrekken (lid 2), niet het oordeel over de ontwrichting (lid 1). -/
theorem art1_80e_182_verwijzing :
    let p := Scheidingssoort.ontbindingPartnerschap.vanToepassing
    lidGeldt p "1:156" = true ∧ lidGeldt p "1:157" 7 = true ∧ lidGeldt p "1:165" = true ∧ lidGeldt (art1_80de_vanToepassing false) "1:165" = false ∧
      [1, 2].map (lidGeldt Scheidingssoort.ontbindingNaTafelEnBed.vanToepassing "1:154" ·) = [false, true] ∧ [1, 2].map (lidGeldt Scheidingssoort.echtscheiding.vanToepassing "1:154" ·) = [true, true] := by decide +kernel

/-- Art. 1:169 lid 1 en 2: een scheiding van tafel en bed kan "op dezelfde grond en op dezelfde wijze als echtscheiding". Het pensioenverweer van art. 1:153 is niet van toepassing, dus dat houdt haar niet tegen. -/
@[artikel "1:169" 1, artikel "1:169" 2]
def art1_169_beslissing (w : Verzoekwijze) (uitspraak : Afgiftetijdstip) : Verzoekbeslissing := if w.gegrond uitspraak then .toewijzen else .afwijzen

/-- **Een pensioenverweer houdt een echtscheiding tegen, maar een scheiding van tafel en bed niet**: art. 1:169 lid 2 noemt art. 1:153 niet, en het huwelijk blijft bestaan. Voor de rest is de uitkomst gelijk. -/
theorem art1_169_pensioen (u : Afgiftetijdstip) (w : Verzoekwijze) :
    (art1_169_beslissing (.eenzijdig true (some { vooruitzicht := .gaatTeloor }) false) u = .toewijzen ∧ ({ wijze := .eenzijdig true (some { vooruitzicht := .gaatTeloor }) false, uitspraak := u } : Scheidingsverzoek).toewijzen = false) ∧
      (({ wijze := w, uitspraak := u } : Scheidingsverzoek).toewijzen = true → art1_169_beslissing w u = .toewijzen) ∧ lidGeldt Scheidingssoort.tafelEnBed.vanToepassing "1:153" = false := by
  refine ⟨⟨rfl, rfl⟩, fun h => ?_, by decide +kernel⟩
  cases g : w.gegrond u
  · simp [Scheidingsverzoek.toewijzen, Scheidingsverzoek.beslissing, g] at h
  · simp [art1_169_beslissing, g]

/-- Art. 1:169 lid 2: de duur van de alimentatie na een scheiding van tafel en bed. De termijnen beginnen bij de inschrijving in het huwelijksgoederenregister (`a.inschrijving`), en "de duur van het huwelijk wordt berekend tot die dag". Gekozen lezing: dat
geldt ook voor de vijftien jaar van art. 1:157 lid 2 en 3. Andere lezing: die blijft gemeten op de dag van het verzoek. -/
@[artikel "1:169" 2]
def Alimentatieduur.bijTafelEnBed (a : Alimentatieduur) : Alimentatieduur := { a with duurTot := some a.inschrijving }

/-- Art. 1:160 en 1:169 lid 3: wanneer de alimentatie eindigt. `volgensTermijn`: volgens art. 1:156 lid 3, 1:157 of 1:158. `nieuweRelatie`: wat de gerechtigde deed, en wanneer; dat telt alleen waar art. 1:160 geldt. De plicht uit een scheiding van tafel en
bed "eindigt bij ontbinding van het huwelijk" (`huwelijkOntbonden`), en ook bij een ingeschreven verzoening (`verzoend`, zie `Verzoening.eindigtOp`): dan herleven de gevolgen van het huwelijk "alsof er geen scheiding van tafel en bed had
plaatsgehad" (art. 1:176 lid 2). -/
@[artikel "1:160", artikel "1:169" 3, artikel "1:176" 2, artikel "1:182"]
def Scheidingssoort.eindeAlimentatie (s : Scheidingssoort) (volgensTermijn : Dag) (nieuweRelatie : Option (NieuweRelatie × Dag)) (huwelijkOntbonden : Option Dag) (verzoend : Option Dag := none) : Dag :=
  let naRelatie := match nieuweRelatie with
    | some (r, d) => if lidGeldt s.vanToepassing "1:160" && r.eindigtAlimentatie then min volgensTermijn d else volgensTermijn
    | none => volgensTermijn
  if s == .tafelEnBed then
    let naOntbinding := huwelijkOntbonden.elim naRelatie (min naRelatie)
    verzoend.elim naOntbinding (min naOntbinding)
  else naRelatie

/-- **Wie van tafel en bed gescheiden is en gaat samenwonen, verliest zijn alimentatie niet**: art. 1:160 geldt niet. Zij eindigt wel als het huwelijk wordt ontbonden; na die ontbinding, en na een echtscheiding, maakt samenwonen er een einde aan. Een
verzoening van echtgenoten die van tafel en bed gescheiden zijn, beëindigt haar ook, maar alleen als die op verzoek van allebei is ingeschreven. -/
@[artikel "1:169" 3]
theorem art1_169_samenwonen (t d o : Dag) (h : d < t) (k : o < t) :
    Scheidingssoort.tafelEnBed.eindeAlimentatie t (some (.samenlevenAlsGehuwd, d)) none = t ∧ Scheidingssoort.tafelEnBed.eindeAlimentatie t (some (.samenlevenAlsGehuwd, d)) (some o) = o ∧
      Scheidingssoort.echtscheiding.eindeAlimentatie t (some (.samenlevenAlsGehuwd, d)) none = d ∧ Scheidingssoort.ontbindingNaTafelEnBed.eindeAlimentatie t (some (.samenlevenAlsGehuwd, d)) (some o) = d ∧
      Scheidingssoort.echtscheiding.eindeAlimentatie t (some (.andereRelatie, d)) none = t ∧
      Scheidingssoort.tafelEnBed.eindeAlimentatie t none none (Verzoening.eindigtOp { verzoekers := [.eerste, .tweede], ingeschreven := some (.huwelijksgoederen, d) }) = d ∧
      Scheidingssoort.tafelEnBed.eindeAlimentatie t none none (Verzoening.eindigtOp { verzoekers := [.eerste], ingeschreven := some (.huwelijksgoederen, d) }) = t := by
  have e : ([.tafelEnBed, .echtscheiding, .ontbindingNaTafelEnBed] : List Scheidingssoort).map (fun s => lidGeldt s.vanToepassing "1:160") = [false, true, true] := by decide +kernel
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  have m (a b : Nat) (l : a < b) : min b a = a := Nat.min_eq_right (Nat.le_of_lt l)
  simp [Scheidingssoort.eindeAlimentatie, e, NieuweRelatie.eindigtAlimentatie, m d t h, m o t k, Verzoening.eindigtOp, Option.filter]

/-- Wangedrag van de andere echtgenoot: hij maakt zich daaraan "gedurig" schuldig. -/
@[artikel "1:179" 2, artikel "1:180" 2]
structure Wangedrag where
  /-- Art. 1:179 lid 2: zo erg dat "niet kan worden gevergd het huwelijk te doen voortbestaan". -/
  voortbestaanNietTeVergen : Bool := false
  /-- Art. 1:180 lid 2 onder b: zo erg dat "naar redelijkheid generlei verstrekking van levensonderhoud zou kunnen worden gevergd". -/
  levensonderhoudNietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Hoe de ontbinding wordt verzocht. -/
@[artikel "1:179" 1, artikel "1:181"]
inductive Huwelijksontbindingswijze where
  /-- Door een van beiden. `bekortTot`: het aantal maanden waartoe de rechter de drie jaar op zijn verzoek bekort. -/
  | eenzijdig (verweer : Option Pensioenverweer) (wangedrag : Wangedrag) (bekortTot : Option Nat)
  /-- Samen (art. 1:181), met de keren dat een van hen het verzoek introk (art. 1:154 lid 2). -/
  | gemeenschappelijk (intrekkingen : List Afgiftetijdstip)
  deriving DecidableEq, Repr

/-- Een verzoek om het huwelijk na scheiding van tafel en bed te ontbinden. -/
@[artikel "1:179" 1, artikel "1:179" 2, artikel "1:180" 1, artikel "1:180" 2, artikel "1:181"]
structure Ontbindingsverzoek where
  /-- De beschikking tot scheiding van tafel en bed; de scheiding duurt vanaf haar inschrijving (art. 1:173). -/
  scheiding : Scheidingsbeschikking
  /-- Art. 1:176: de verzoening, als die er was. -/
  verzoening : Option Verzoening := none
  wijze : Huwelijksontbindingswijze
  uitspraak : Afgiftetijdstip
  deriving DecidableEq, Repr

/-- Art. 1:179 lid 1 en 2: hoeveel maanden de scheiding moet hebben geduurd: drie jaar, bij wangedrag te bekorten "tot ten minste een jaar". -/
@[artikel "1:179" 1, artikel "1:179" 2]
def Wangedrag.wachttijd (w : Wangedrag) (bekortTot : Option Nat) : Nat := if w.voortbestaanNietTeVergen then max 12 (min 36 (bekortTot.getD 36)) else 36

/-- Art. 1:173 lid 1 en 1:176 lid 1: sinds wanneer zijn zij op dag `op` van tafel en bed gescheiden? `none`: zij zijn het niet, of niet meer, omdat de scheiding door een verzoening is geëindigd. -/
@[artikel "1:173" 1, artikel "1:176" 1, artikel "1:179" 1, artikel "1:181"]
def Scheidingsbeschikking.tafelEnBedSinds (b : Scheidingsbeschikking) (v : Option Verzoening) (op : Dag) : Option Dag :=
  if b.soort == .tafelEnBed then b.totStand.filter fun sinds => (v.bind (·.eindigtOp)).all fun e => decide (e < sinds) || decide (op < e) else none

/-- Art. 1:179–1:182: wat beslist de rechter? Zijn zij niet (meer) van tafel en bed gescheiden, dan valt er langs deze weg niets te ontbinden. Eenzijdig kan het als de scheiding "ten minste drie jaren heeft geduurd" op de dag van de uitspraak, en
met hetzelfde pensioenverweer als bij echtscheiding, behalve bij wangedrag van art. 1:180 lid 2 onder b. Samen
kan het altijd, tot een van beiden het verzoek intrekt. Gekozen lezing: de drie jaar hoeven bij de indiening nog niet voorbij te zijn, want lid 1 koppelt ze aan het uitspreken. Andere lezing: dan al wel. -/
@[artikel "1:179" 1, artikel "1:179" 2, artikel "1:180" 1, artikel "1:180" 2, artikel "1:181", artikel "1:182"]
def Ontbindingsverzoek.beslissing (o : Ontbindingsverzoek) : Verzoekbeslissing :=
  match o.scheiding.tafelEnBedSinds o.verzoening o.uitspraak.dag, o.wijze with
  | none, _ => .afwijzen
  | some sinds, .eenzijdig verweer wangedrag bekortTot =>
      if o.uitspraak.dag < Kalender.maandenLater sinds (wangedrag.wachttijd bekortTot) then .afwijzen
      else if verweer.any (·.houdtTegen wangedrag.levensonderhoudNietTeVergen) then .eerstVoorziening else .toewijzen
  | some sinds, .gemeenschappelijk intrekkingen => if verzoekIngetrokken intrekkingen o.uitspraak || decide (o.uitspraak.dag < sinds) then .afwijzen else .toewijzen

/-- **Echtscheiding kan meteen, ontbinding na scheiding van tafel en bed pas na drie jaar**, als de ander niet meewerkt. Wie eenmaal van tafel en bed gescheiden is, kan niet terug naar de snelle weg (art. 1:150). Ingeschreven op 10 februari 2021: de rechter kan
vanaf 10 februari 2024 uitspreken, ook als eerder is verzocht. Zonder inschrijving in het huwelijksgoederenregister is er niets te ontbinden. -/
theorem art1_179_langereWeg :
    let dag := Datum.nr ⟨2021, 2, 10⟩
    let s : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := dag, verzoekInschrijving := some dag, ingeschreven := some (.huwelijksgoederen, dag) }
    let o (d : Datum) : Ontbindingsverzoek := { scheiding := s, wijze := .eenzijdig none {} none, uitspraak := ⟨d.nr, 600⟩ }
    ({ wijze := .eenzijdig true none false, uitspraak := ⟨dag, 600⟩ } : Scheidingsverzoek).toewijzen = true ∧ ({ wijze := .eenzijdig true none false, alTafelEnBedGescheiden := true, uitspraak := ⟨dag, 600⟩ } : Scheidingsverzoek).toewijzen = false ∧
      (o ⟨2024, 2, 9⟩).beslissing = .afwijzen ∧ (o ⟨2024, 2, 10⟩).beslissing = .toewijzen ∧ { o ⟨2024, 2, 10⟩ with scheiding := { s with ingeschreven := some (.burgerlijkeStand, dag) } }.beslissing = .afwijzen := by decide +kernel

/-- **Na een verzoening is er niets meer te ontbinden, ook niet als de scheiding drie jaar geleden begon en ook niet op verzoek van allebei**: dan is een echtscheiding nodig. Een verzoening die niet is ingeschreven, verandert niets. -/
theorem art1_176_179_verzoend :
    let dag := Datum.nr ⟨2021, 2, 10⟩
    let s : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := dag, verzoekInschrijving := some dag, ingeschreven := some (.huwelijksgoederen, dag) }
    let v : Verzoening := { verzoekers := [.eerste, .tweede], ingeschreven := some (.huwelijksgoederen, Datum.nr ⟨2022, 3, 1⟩) }
    let o : Ontbindingsverzoek := { scheiding := s, verzoening := some v, wijze := .eenzijdig none {} none, uitspraak := ⟨Datum.nr ⟨2024, 2, 10⟩, 600⟩ }
    o.beslissing = .afwijzen ∧ { o with wijze := .gemeenschappelijk [] }.beslissing = .afwijzen ∧ { o with verzoening := some { v with ingeschreven := none } }.beslissing = .toewijzen ∧
      { o with wijze := .gemeenschappelijk [], uitspraak := ⟨Datum.nr ⟨2022, 2, 28⟩, 600⟩ }.beslissing = .toewijzen ∧ s.tafelEnBedSinds (some v) (Datum.nr ⟨2022, 3, 1⟩) = none ∧ s.tafelEnBedSinds none (Datum.nr ⟨2022, 3, 1⟩) = some dag := by decide +kernel

/-- **Wangedrag kan de drie jaar tot één jaar bekorten, maar neemt het pensioenverweer pas weg als het zo erg is dat ook levensonderhoud niet kan worden gevergd.** Korter dan een jaar kan niet. -/
theorem art1_179_180_wangedrag :
    let dag := Datum.nr ⟨2023, 2, 10⟩
    let s : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := dag, verzoekInschrijving := some dag, ingeschreven := some (.huwelijksgoederen, dag) }
    let b (v : Option Pensioenverweer) (w : Wangedrag) (tot : Option Nat) (d : Datum) := ({ scheiding := s, wijze := .eenzijdig v w tot, uitspraak := ⟨d.nr, 600⟩ } : Ontbindingsverzoek).beslissing
    let verweer : Option Pensioenverweer := some { vooruitzicht := .gaatTeloor }
    let erg : Wangedrag := { voortbestaanNietTeVergen := true }
    b none erg (some 12) ⟨2024, 2, 10⟩ = .toewijzen ∧ b none erg (some 6) ⟨2024, 2, 9⟩ = .afwijzen ∧ b none erg none ⟨2024, 2, 10⟩ = .afwijzen ∧ b none { levensonderhoudNietTeVergen := true } (some 12) ⟨2024, 2, 10⟩ = .afwijzen ∧
      b verweer erg (some 12) ⟨2024, 2, 10⟩ = .eerstVoorziening ∧ b verweer { erg with levensonderhoudNietTeVergen := true } (some 12) ⟨2024, 2, 10⟩ = .toewijzen ∧ b verweer {} none ⟨2026, 2, 10⟩ = .eerstVoorziening ∧
      b (some { vooruitzicht := .gaatTeloor, kanZelfVoorzien := true }) {} none ⟨2026, 2, 10⟩ = .toewijzen := by decide +kernel

/-- **De rechter kan de drie jaar alleen bekorten, en niet tot minder dan een jaar**; zonder wangedrag blijft het drie jaar, wat er ook is verzocht. -/
theorem art1_179_lid2_bekorten (b : Option Nat) :
    [some 6, some 12, some 20, some 48, none].map ({ voortbestaanNietTeVergen := true } : Wangedrag).wachttijd = [12, 12, 20, 36, 36] ∧ ({} : Wangedrag).wachttijd b = 36 ∧
      12 ≤ ({ voortbestaanNietTeVergen := true } : Wangedrag).wachttijd b ∧ ({ voortbestaanNietTeVergen := true } : Wangedrag).wachttijd b ≤ 36 := by
  refine ⟨by decide, rfl, Nat.le_max_left .., ?_⟩
  exact Nat.max_le.2 ⟨by decide, Nat.min_le_left ..⟩

/-- **Verzoenen zij zich op de dag waarop de scheiding van tafel en bed is ingeschreven, dan is die meteen voorbij**; willen zij juist samen verder naar een ontbinding, dan kan die op dezelfde dag, maar niet eerder. -/
theorem art1_176_181_zelfdeDag :
    let dag := Datum.nr ⟨2024, 2, 1⟩
    let s : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := dag, verzoekInschrijving := some dag, ingeschreven := some (.huwelijksgoederen, dag) }
    let v : Verzoening := { verzoekers := [.eerste, .tweede], ingeschreven := some (.huwelijksgoederen, dag) }
    let samen (op : Dag) := ({ scheiding := s, wijze := .gemeenschappelijk [], uitspraak := ⟨op, 600⟩ } : Ontbindingsverzoek).beslissing
    s.tafelEnBedSinds (some v) dag = none ∧ s.tafelEnBedSinds (some v) (dag + 30) = none ∧ samen dag = .toewijzen ∧ samen (dag - 1) = .afwijzen := by decide +kernel

/-- **Samen kunnen zij het huwelijk meteen laten ontbinden, zonder wachttijd, maar trekt een van hen het verzoek vóór de uitspraak in, dan gaat het niet door** (art. 1:182 met 1:154 lid 2). -/
theorem art1_181_182_samen :
    let dag := Datum.nr ⟨2024, 2, 1⟩
    let s : Scheidingsbeschikking := { soort := .tafelEnBed, krachtVanGewijsde := dag, verzoekInschrijving := some dag, ingeschreven := some (.huwelijksgoederen, dag) }
    let b (i : List Afgiftetijdstip) := ({ scheiding := s, wijze := .gemeenschappelijk i, uitspraak := ⟨dag + 8, 600⟩ } : Ontbindingsverzoek).beslissing
    b [] = .toewijzen ∧ b [⟨dag + 7, 600⟩] = .afwijzen ∧ b [⟨dag + 8, 601⟩] = .toewijzen := by decide +kernel

/-- Art. 1:182: wat er van een termijn overblijft: verminderd "met de tijd gedurende welke tijdens de scheiding van tafel en bed een verplichting tot levensonderhoud jegens de andere echtgenoot bestond". In dagen. -/
@[artikel "1:182"]
def art1_182_resterend (termijn alVerplicht : Nat) : Nat := termijn - alVerplicht

/-- Art. 1:182: wanneer de alimentatie na de ontbinding eindigt. De termijnen van art. 1:156 lid 3 en 1:157 lid 1 tot en met 5 (voor lid 7 zie `art1_182_verlengdTot`) gelden vanaf de inschrijving van de ontbinding (`a.inschrijving`), verminderd met
de tijd waarin er al een plicht was. De duur van het
huwelijk telt tot de inschrijving van de scheiding van tafel en bed. -/
@[artikel "1:182"]
def art1_182_einde (a : Alimentatieduur) (scheidingIngeschreven : Datum) (rechter : Option Rechterstermijn) (alVerplicht : Nat) : Dag :=
  a.inschrijving.nr + art1_182_resterend (art1_156_lid3_einde { a with duurTot := some scheidingIngeschreven } rechter - a.inschrijving.nr) alVerplicht

/-- Art. 1:182 met 1:157 lid 7: tot welke dag de rechter de alimentatie na de ontbinding verlengt met een `termijn` in dagen. Ook de termijn van het "zevende lid" wordt "verminderd met de tijd gedurende welke tijdens de scheiding van tafel en bed een
verplichting tot levensonderhoud jegens de andere echtgenoot bestond". Gekozen lezing: met die hele tijd, ook als zij al van de eerste termijn is afgetrokken, want de tekst noemt lid 7 naast lid 1 tot en met 5. Andere lezing: alleen met wat daar nog niet is
afgetrokken. `none`: geen verlenging. -/
@[artikel "1:182", artikel "1:157" 7]
def art1_182_verlengdTot (v : Alimentatieverlenging) (termijn alVerplicht : Nat) : Option Dag := if v.toewijsbaar then some (v.einde + art1_182_resterend termijn alVerplicht) else none

/-- **Ook een verlenging na de ontbinding wordt korter door de alimentatie tijdens de scheiding van tafel en bed**: vijf jaar verlenging na drie jaar plicht geeft twee jaar. Was de plicht even lang als de verlenging, dan komt er niets bij. -/
theorem art1_182_lid7_korter (v : Alimentatieverlenging) (h : v.toewijsbaar = true) (t p : Nat) (k : t ≤ p) :
    art1_182_verlengdTot v 1825 1095 = some (v.einde + 730) ∧ art1_182_verlengdTot v t 0 = some (v.einde + t) ∧ art1_182_verlengdTot v t p = some v.einde ∧ art1_182_verlengdTot { v with nietTeVergen := false } t p = none := by
  simp [art1_182_verlengdTot, art1_182_resterend, h, Nat.sub_eq_zero_of_le k]
  simp [Alimentatieverlenging.toewijsbaar]

/-- **De omweg over tafel en bed levert geen extra alimentatie op**: de tijd ervoor en de tijd erna zijn samen precies de termijn van art. 1:157, tenzij er tijdens de scheiding al langer een plicht was dan die termijn; dan komt er niets meer bij. -/
theorem art1_182_geenVoordeel (a : Alimentatieduur) (s : Datum) (r : Option Rechterstermijn) (v : Nat) :
    v + (art1_182_einde a s r v - a.inschrijving.nr) = max v (art1_156_lid3_einde { a with duurTot := some s } r - a.inschrijving.nr) := by
  simp only [art1_182_einde, art1_182_resterend, Nat.add_sub_cancel_left]
  omega

/-- **De jaren van de scheiding van tafel en bed tellen niet mee voor de duur van het huwelijk.** Getrouwd op 1 januari 2016, van tafel en bed op 1 januari 2021, ontbonden op 1 januari 2024: vijf jaar huwelijk, dus tweeënhalf jaar alimentatie, en die is na
drie jaar al betaald. Bij een echtscheiding op die dag was het nog vier jaar geweest. **Ook de termijn voor een jong kind wordt korter**: is het jongste kind op 1 januari 2019 geboren, dan eindigt de alimentatie als het negen is en niet als het twaalf is. -/
theorem art1_182_kind :
    let a : Alimentatieduur := { huwelijk := ⟨2016, 1, 1⟩, verzoek := ⟨2023, 6, 1⟩, inschrijving := ⟨2024, 1, 1⟩, geborenGerechtigde := ⟨1985, 1, 1⟩, aowDatum := ⟨2053, 1, 1⟩ }
    let scheiding : Datum := ⟨2021, 1, 1⟩
    let betaald := a.inschrijving.nr - scheiding.nr
    let kind := { a with jongsteKind := some ⟨2019, 1, 1⟩ }
    Kalender.datumVan (art1_182_einde a scheiding none betaald) = ⟨2024, 1, 1⟩ ∧ Kalender.datumVan (art1_182_einde a scheiding none 0) = ⟨2026, 7, 2⟩ ∧ Kalender.datumVan a.einde = ⟨2028, 1, 1⟩ ∧
      Kalender.datumVan (art1_182_einde kind scheiding none betaald) = ⟨2028, 1, 2⟩ ∧ Kalender.datumVan kind.einde = ⟨2031, 1, 1⟩ := by decide +kernel

/-- **Bij een scheiding van tafel en bed telt de duur tot de inschrijving, bij een echtscheiding tot het verzoek**, voor de vraag of het huwelijk langer dan vijftien jaar duurde. Wie op de dag af vijftien jaar getrouwd was bij het verzoek, krijgt na een
scheiding van tafel en bed dus tien jaar in plaats van vijf. -/
theorem art1_169_lid2_duur :
    let a : Alimentatieduur := { huwelijk := ⟨2005, 3, 1⟩, verzoek := ⟨2020, 3, 1⟩, inschrijving := ⟨2020, 9, 1⟩, geborenGerechtigde := ⟨1965, 6, 1⟩, aowDatum := ⟨2032, 9, 1⟩ }
    Kalender.datumVan a.einde = ⟨2025, 9, 1⟩ ∧ Kalender.datumVan a.bijTafelEnBed.einde = ⟨2030, 9, 1⟩ ∧ a.bijTafelEnBed.lid1 = a.lid1 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
