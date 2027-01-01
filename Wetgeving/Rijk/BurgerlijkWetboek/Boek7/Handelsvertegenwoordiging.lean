import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Agentuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagStaandeVoet

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 10: handelsvertegenwoordigers (art. 7:687 tot en met 7:689)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De handelsvertegenwoordiger doet hetzelfde werk als een handelsagent (`Agentuur.lean`), maar is in dienst. Een deel van de regels over de agentuur geldt ook voor hem.

**Lezingen.**
1. *Zwijgen is vrijheid (7:688).* Van een lid dat volgens lid 1 geldt maar in lid 2 tot en met 4 niet voorkomt, mogen partijen afwijken: art. 7:431 lid 3 en 7:432 lid 1 en 2. Andere lezing: voor art. 7:432 lid 2 geldt via lid 1 ook het verbod van art. 7:445 lid 1; dat artikel staat niet in de opsomming van lid 1.
2. *Slechts schriftelijk (7:688 lid 4).* Ook een collectieve arbeidsovereenkomst is op schrift gesteld. De tekst zegt "schriftelijk" en niet "bij schriftelijke overeenkomst", zoals titel 10 elders. Andere lezing: alleen een afspraak tussen de patroon en de handelsvertegenwoordiger zelf. Een regeling van een bestuursorgaan noemt dit lid niet.
3. *Regelmatige opzegging (7:689).* De regel geldt voor de vergoeding van art. 7:672 lid 11 en die van art. 7:677 lid 2 en 3. Ook bij een contract dat niet tussentijds kan worden opgezegd, wordt zo gerekend (art. 7:677 lid 3 onder b en lid 4), en ook de grens bij matigen telt de provisie mee. Andere lezing: alleen waar een opzegtermijn geldt.
4. *Aan welke voorwaarde het recht op provisie hangt (7:688 met 7:426, 7:431 en 7:432).* Art. 7:431 lid 1 zegt voor welke overeenkomsten er provisie is, art. 7:426 lid 2 wat er gebeurt als zij niet worden uitgevoerd, en art. 7:432 lid 2 dat die voorwaarde uitdrukkelijk moet zijn gemaakt. Is de derde klaar, dan is er recht, ook als het uitblijven niet aan de patroon ligt: art. 7:432 lid 3 zegt "uiterlijk". Andere lezing: art. 7:426 lid 2 gaat voor.
5. *Ruimte in het lid zelf (7:688 lid 2).* Een schriftelijke afspraak die art. 7:429 lid 2 of 7:433 lid 1 of 3 zelf toelaat, is geen afwijking van dat lid.

**Invoer.** Welk bedrag aan provisie per maand de rechter aanhoudt: art. 7:689 noemt de factoren en geen formule.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat het is (art. 7:687) -/

/-- Een overeenkomst om te bemiddelen, met wat art. 7:687 erover wil weten. -/
@[artikel "7:687"]
structure Vertegenwoordigingsafspraak where
  contract : Contract
  /-- Hij verbindt zich "bij de totstandkoming van overeenkomsten bemiddeling te verlenen". Dat hij die ook sluit, is "eventueel". -/
  bemiddeling : Bool := true
  /-- Het loon bestaat "geheel of gedeeltelijk uit provisie". -/
  provisieloon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:687: is dit een overeenkomst van handelsvertegenwoordiging? Zij "is een arbeidsovereenkomst". -/
@[artikel "7:687"]
def art7_687_handelsvertegenwoordiging (v : Vertegenwoordigingsafspraak) : Bool := art7_610_arbeidsovereenkomst v.contract && v.bemiddeling && v.provisieloon

/-- **Een handelsvertegenwoordiger is werknemer en nooit handelsagent.** Hetzelfde werk voor dezelfde provisie is agentuur als hij niet in dienst is. Een verkoper met alleen een vast loon is een gewone werknemer. -/
theorem art7_687_geenAgent (v : Vertegenwoordigingsafspraak) (h : art7_687_handelsvertegenwoordiging v = true) (b : Bool) :
    art7_610_arbeidsovereenkomst v.contract = true ∧ art7_428_lid1_agentuur v.contract b = false ∧ art7_687_handelsvertegenwoordiging { v with provisieloon := false } = false ∧ art7_687_handelsvertegenwoordiging { v with bemiddeling := false } = false := by
  simp only [art7_687_handelsvertegenwoordiging, Bool.and_eq_true] at h
  have a := h.1.1
  refine ⟨a, ?_, by simp [art7_687_handelsvertegenwoordiging], by simp [art7_687_handelsvertegenwoordiging]⟩
  cases k : art7_428_lid1_agentuur v.contract b with
  | false => rfl
  | true =>
    simp only [art7_428_lid1_agentuur, Bool.and_eq_true] at k
    have o := art7_425_is_opdracht _ _ k.1
    unfold art7_400_opdracht at o
    split at o <;> simp_all

/-- **Het verschil tussen de twee is het woord "ondergeschikt".** -/
theorem art7_687_inDienst (t : Tegenprestatie) (h : t ≠ .geen) : let c (inDienst : Bool) : Contract := ⟨.werk .dienst inDienst .onbepaald, t⟩
    art7_687_handelsvertegenwoordiging { contract := c true } = true ∧ art7_428_lid1_agentuur (c true) true = false ∧
    art7_687_handelsvertegenwoordiging { contract := c false } = false ∧ art7_428_lid1_agentuur (c false) true = true := by cases t <;> simp_all <;> decide

/-! ## Welke regels over de agentuur ook gelden (art. 7:688) -/

/-- Een lid van een artikel over de bemiddeling of de agentuur. Art. 7:434 heeft geen leden; dat is hier lid 1. -/
@[artikel "7:688" 1]
structure Agentuurlid where
  artikel : Nat
  lid : Nat
  deriving DecidableEq, Repr

/-- Art. 7:688 lid 1: wat "van overeenkomstige toepassing" is. Van art. 7:430 alleen "leden 2 tot en met 4". -/
@[artikel "7:688" 1]
def art7_688_lid1_toepasselijk : List Agentuurlid :=
  [⟨426, 1⟩, ⟨426, 2⟩, ⟨429, 1⟩, ⟨429, 2⟩, ⟨429, 3⟩, ⟨429, 4⟩, ⟨430, 2⟩, ⟨430, 3⟩, ⟨430, 4⟩, ⟨431, 1⟩, ⟨431, 2⟩, ⟨431, 3⟩, ⟨432, 1⟩, ⟨432, 2⟩, ⟨432, 3⟩, ⟨433, 1⟩, ⟨433, 2⟩, ⟨433, 3⟩, ⟨433, 4⟩, ⟨434, 1⟩]

/-- Art. 7:688 lid 2: hiervan "kan niet worden afgeweken". -/
@[artikel "7:688" 2]
def art7_688_lid2_dwingend : List Agentuurlid := [⟨426, 2⟩, ⟨429, 1⟩, ⟨429, 2⟩, ⟨429, 3⟩, ⟨429, 4⟩, ⟨430, 2⟩, ⟨430, 3⟩, ⟨430, 4⟩, ⟨431, 2⟩, ⟨433, 1⟩, ⟨433, 2⟩, ⟨433, 3⟩, ⟨433, 4⟩]

/-- Art. 7:688 lid 3: hiervan "kan niet ten nadele van de handelsvertegenwoordiger worden afgeweken". -/
@[artikel "7:688" 3]
def art7_688_lid3_nietTenNadele : List Agentuurlid := [⟨432, 3⟩, ⟨434, 1⟩]

/-- Art. 7:688 lid 4: hiervan "kan slechts schriftelijk ten nadele van de handelsvertegenwoordiger worden afgeweken". -/
@[artikel "7:688" 4]
def art7_688_lid4_schriftelijk : List Agentuurlid := [⟨426, 1⟩, ⟨431, 1⟩]

/-- Art. 7:688: hoe dwingend een lid voor de handelsvertegenwoordiger is. `none`: het geldt voor hem niet. -/
@[artikel "7:688" 1, artikel "7:688" 2, artikel "7:688" 3, artikel "7:688" 4]
def Agentuurlid.bijVertegenwoordiger (l : Agentuurlid) : Option Arbeidsdwang :=
  if !art7_688_lid1_toepasselijk.contains l then none
  else if art7_688_lid2_dwingend.contains l then some (.dwingend none)
  else if art7_688_lid3_nietTenNadele.contains l then some .nooitTenNadele
  else if art7_688_lid4_schriftelijk.contains l then some (.tenNadeleAlleen [.schriftelijk, .cao] none)
  else some .regelend

/-- Waar dit lid in de opsomming van art. 7:445 lid 1 staat. -/
@[artikel "7:445" 1]
def Agentuurlid.absoluut (l : Agentuurlid) : Option AgentuurAbsoluut :=
  if l.artikel == 429 then some .art429 else if l.artikel == 430 then some .art430 else if l.artikel == 433 then some .art433
  else ([(⟨426, 2⟩, .art426Lid2), (⟨431, 2⟩, .art431Lid2), (⟨432, 2⟩, .art432Lid2)] : List (Agentuurlid × AgentuurAbsoluut)).lookup l

/-- Waar dit lid in de opsomming van art. 7:445 lid 2 staat. -/
@[artikel "7:445" 2]
def Agentuurlid.half (l : Agentuurlid) : Option AgentuurHalf := ([(⟨432, 3⟩, .art432Lid3), (⟨434, 1⟩, .art434)] : List (Agentuurlid × AgentuurHalf)).lookup l

/-- Art. 7:445: het gevolg van een beding dat bij een handelsagent van dit lid afwijkt. -/
@[artikel "7:445" 1, artikel "7:445" 2]
def Agentuurlid.bijAgent (l : Agentuurlid) (tenNadele : Bool) : Geldigheid := match l.absoluut, l.half with
  | some a, _ => art7_445_lid1 [a]
  | none, some h => art7_445_lid2 [h] tenNadele false
  | none, none => .geldig

/-- **Wat lid 2, 3 en 4 noemen, geldt ook volgens lid 1, en geen lid staat er twee keer in.** Zij zwijgen over drie leden: de verdeling met een voorganger (7:431 lid 3), het stilzwijgend aanvaarden van een order (7:432 lid 1) en de eis dat een voorwaarde uitdrukkelijk is gemaakt (7:432 lid 2).
De algemene plicht van 7:430 lid 1, de klantenvergoeding (7:442) en het concurrentiebeding van een agent (7:443) gelden voor de handelsvertegenwoordiger niet. -/
theorem art7_688_verdeling : let bijzonder := art7_688_lid2_dwingend ++ art7_688_lid3_nietTenNadele ++ art7_688_lid4_schriftelijk
    bijzonder.all art7_688_lid1_toepasselijk.contains = true ∧ bijzonder.Nodup ∧ art7_688_lid1_toepasselijk.Nodup ∧
    art7_688_lid1_toepasselijk.filter (!bijzonder.contains ·) = [⟨431, 3⟩, ⟨432, 1⟩, ⟨432, 2⟩] ∧ (∀ l ∈ [⟨430, 1⟩, ⟨435, 1⟩, ⟨442, 1⟩, ⟨443, 1⟩], Agentuurlid.bijVertegenwoordiger l = none) := by decide

/-- **Van de leden die 7:688 lid 1 noemt, is er op papier één waarbij de handelsvertegenwoordiger slechter is beschermd dan een handelsagent.** De regel dat een beding over de uitvoering uitdrukkelijk moet zijn (7:432 lid 2), is alleen voor de agent dwingend. Zonder papier is hij juist beter beschermd: afwijken van zijn recht op loon en provisie (7:426 lid 1 en 7:431 lid 1) kan dan niet, bij de agent wel.
Voor een cao is het net als op papier. Wat 7:688 lid 1 niet noemt, blijft hier buiten beschouwing; zo is 7:430 lid 1 voor de agent wel dwingend. -/
theorem art7_688_en_7_445 : let anders (b : Afspraakbron) (nadeel : Bool) := art7_688_lid1_toepasselijk.filter fun l => l.bijVertegenwoordiger.map (·.beding b nadeel) != some (l.bijAgent nadeel)
    anders .schriftelijk true = [⟨432, 2⟩] ∧ anders .cao true = [⟨432, 2⟩] ∧ anders .mondeling true = [⟨426, 1⟩, ⟨431, 1⟩, ⟨432, 2⟩] ∧ anders .bestuursorgaan true = anders .mondeling true ∧ anders .mondeling false = [⟨432, 2⟩] ∧
    Agentuurlid.bijAgent ⟨432, 2⟩ true = .nietig ∧ Agentuurlid.bijAgent ⟨430, 1⟩ true = .nietig := by decide

/-- **Drie graden.** Van de opgave van de provisie (7:433) kan niet worden afgeweken, ook niet in zijn voordeel; zo'n beding is nietig. Wat het artikel zelf op papier toelaat, is geen afwijking: een opgave per twee of drie maanden en inzage door een derde, en bij 7:429 lid 2 een ruimer beding van delcredere. Later betalen dan de opgave is vernietigbaar, eerder betalen mag. Minder provisie dan de wet geeft, kan alleen op papier. -/
theorem art7_688_graden (b : Afspraakbron) : let g (a l : Nat) (nadeel : Bool) := (Agentuurlid.bijVertegenwoordiger ⟨a, l⟩).map (·.beding b nadeel)
    g 433 1 true = some .nietig ∧ g 433 1 false = some .nietig ∧ g 434 1 true = some .vernietigbaar ∧ g 434 1 false = some .geldig ∧ g 432 3 true = some .vernietigbaar ∧
    g 431 1 true = some (if b = .schriftelijk ∨ b = .cao then .geldig else .vernietigbaar) ∧ g 431 1 false = some .geldig ∧ g 432 1 true = some .geldig ∧
    art7_433_lid1_periodeGeldig 3 true = true ∧ art7_433_lid1_periodeGeldig 3 false = false ∧ art7_433_lid1_periodeGeldig 4 true = false ∧ art7_433_lid3_inzageAan true true true = .derde ∧ art7_433_lid3_inzageAan true false true = .handelsagent ∧ art7_429_lid2_omvang true true = .schriftelijkAnders := by cases b <;> decide

/-! ## Provisie van de handelsvertegenwoordiger (art. 7:688 lid 1) -/

/-- Een overeenkomst die na het einde van het dienstverband tot stand kwam (art. 7:431 lid 2). -/
@[artikel "7:688" 1, artikel "7:431" 2]
structure Naprovisie where
  /-- a: zij is "hoofdzakelijk" aan zijn werk tijdens het dienstverband te danken. -/
  hoofdzakelijkDoorWerk : Bool := false
  /-- a: "binnen een redelijke termijn" na het einde gesloten. -/
  binnenRedelijkeTermijn : Bool := false
  /-- b: de bestelling is voor het einde ontvangen. -/
  bestellingVoorEinde : Bool := false
  /-- b: "overeenkomstig de voorwaarden bepaald in het eerste lid". -/
  grond : Provisiegrond := {}
  deriving DecidableEq, Repr

/-- Art. 7:688 lid 1 met 7:431 lid 2: geeft deze overeenkomst recht op provisie? -/
@[artikel "7:688" 1, artikel "7:431" 2]
def Naprovisie.recht (n : Naprovisie) : Bool := art7_431_lid2_naEinde true n.hoofdzakelijkDoorWerk n.binnenRedelijkeTermijn n.bestellingVoorEinde n.grond

/-- Wanneer de overeenkomst met de derde tot stand kwam. -/
@[artikel "7:688" 1, artikel "7:431" 1, artikel "7:431" 2]
inductive Ordermoment where
  /-- Lid 1: tijdens het dienstverband. -/
  | tijdens (grond : Provisiegrond)
  /-- Lid 2: na het einde. -/
  | naEinde (n : Naprovisie)
  deriving DecidableEq, Repr

/-- Een order die de handelsvertegenwoordiger aan de patroon deed toekomen (art. 7:432 lid 1). -/
@[artikel "7:688" 1, artikel "7:432" 1]
structure Ordermelding where
  medegedeeldOp : Dag
  /-- Zijn rol bleef beperkt tot bemiddelen. -/
  alleenBemiddeld : Bool := true
  /-- De laatste dag van de afgesproken termijn; `none`: dan is het een maand. -/
  termijnTot : Option Dag := none
  /-- De dag waarop de patroon weigerde of een voorbehoud maakte. -/
  reactie : Option Dag := none
  deriving DecidableEq, Repr

/-- Eén overeenkomst waarover de handelsvertegenwoordiger provisie wil. -/
@[artikel "7:688" 1]
structure Provisieorder where
  moment : Ordermoment
  /-- De patroon heeft de overeenkomst met de derde gesloten. -/
  gesloten : Bool := true
  melding : Option Ordermelding := none
  /-- Hoe het met de uitvoering ging, als de provisie daarvan afhankelijk is gesteld. -/
  uitvoering : Option Uitvoering426 := none
  /-- Art. 7:432 lid 2: dat beding is uitdrukkelijk gemaakt. -/
  uitdrukkelijk : Bool := true
  /-- Art. 7:432 lid 3: de derde heeft zijn deel uitgevoerd, "of dit had moeten doen, indien de principaal zijn deel … had uitgevoerd". -/
  derdeKlaar : Bool := false
  /-- Art. 7:431 lid 3: wat de voorganger na het einde van zijn overeenkomst voor deze order kan vragen. -/
  voorganger : Option Naprovisie := none
  /-- Art. 7:431 lid 3: het is billijk de provisie te verdelen. -/
  billijkVerdeeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:431 lid 1, 2 en 3: valt deze overeenkomst onder zijn provisie? -/
@[artikel "7:688" 1, artikel "7:431" 3]
def Provisieorder.zijnProvisie (o : Provisieorder) : Bool :=
  art7_431_lid3_recht (match o.moment with | .tijdens g => art7_431_lid1_recht true g | .naEinde n => n.recht) (o.voorganger.any (·.recht)) o.billijkVerdeeld

/-- Art. 7:426 lid 1 en 7:432 lid 1: is de overeenkomst op dag `op` gesloten, of geldt de order voor de provisie als aanvaard? -/
@[artikel "7:688" 1, artikel "7:432" 1]
def Provisieorder.aanvaard (o : Provisieorder) (op : Dag) : Bool :=
  o.gesloten || o.melding.any fun m => art7_432_lid1_geachtAanvaard m.alleenBemiddeld m.reactie (art7_432_lid1_uiterlijk m.medegedeeldOp m.termijnTot) op

/-- Art. 7:688 lid 1 met 7:426, 7:431 en 7:432: heeft de handelsvertegenwoordiger op dag `op` recht op provisie? Een beding over de uitvoering dat niet uitdrukkelijk is gemaakt, telt niet. Telt het wel, dan is er recht volgens art. 7:426 lid 2, en in elk geval zodra de derde klaar is (art. 7:432 lid 3). -/
@[artikel "7:688" 1, artikel "7:432" 2, artikel "7:432" 3]
def art7_688_provisie (v : Vertegenwoordigingsafspraak) (o : Provisieorder) (op : Dag) : Bool :=
  let u := if art7_432_lid2_uitdrukkelijk o.uitvoering.isSome o.uitdrukkelijk then o.uitvoering else none
  let recht (u : Option Uitvoering426) := art7_426_loon (art7_687_handelsvertegenwoordiging v) (o.zijnProvisie && o.aanvaard op) u
  recht u || (recht none && !art7_432_lid3_uiterlijk u.isSome o.derdeKlaar false)

/-- **Levert de patroon niet, dan krijgt de handelsvertegenwoordiger toch zijn provisie**, tenzij uitdrukkelijk is afgesproken dat zij van de levering afhangt en het uitblijven niet aan de patroon ligt. Een order uit zijn eigen gebied telt mee, ook als een ander hem binnenhaalde. Zonder handelsvertegenwoordiging geldt dit niet. -/
theorem art7_688_provisie_gevallen (t : Bool) (u : Option Uitvoering426) : let v : Vertegenwoordigingsafspraak := { contract := ⟨.werk .dienst true .onbepaald, .geld⟩ }; let g : Provisiegrond := { klantenkringOfGebied := true }
    let p (u : Option Uitvoering426) (uitdrukkelijk : Bool) := art7_688_provisie v { moment := .tijdens g, uitvoering := u, uitdrukkelijk := uitdrukkelijk } 1
    p (some (.nietUitgevoerd t)) true = t ∧ p u false = true ∧ p (some .nogNiet) true = false ∧ p none true = true ∧
    art7_688_provisie v { moment := .tijdens { g with geenAlleenrecht := true }, uitvoering := u, uitdrukkelijk := false } 1 = false ∧ art7_688_provisie { v with provisieloon := false } { moment := .tijdens g } 1 = false := by
  cases t <;> rcases u with _ | _ | _ | _ | _ <;> decide

/-- **Heeft de klant betaald, dan is de provisie verdiend, ook als de patroon nog niet leverde.** Dat is het uiterste moment bij een beding over de uitvoering, en het geldt ook als de klant had moeten betalen als de patroon had geleverd. Zonder gesloten overeenkomst, of voor een order die niet de zijne is, helpt het niet. -/
theorem art7_688_derdeKlaar (u : Uitvoering426) (b : Bool) : let v : Vertegenwoordigingsafspraak := { contract := ⟨.werk .dienst true .onbepaald, .geld⟩ }; let o : Provisieorder := { moment := .tijdens { tussenkomst := true }, uitvoering := some u, derdeKlaar := true }
    art7_688_provisie v o 1 = true ∧ art7_688_provisie v { o with gesloten := false } 1 = false ∧ art7_688_provisie v { o with moment := .tijdens {} } 1 = false ∧ art7_688_provisie v { o with uitvoering := some .nogNiet, derdeKlaar := b } 1 = b := by
  cases b <;> rcases u with _ | _ | _ | _ <;> decide

/-- **Ook na zijn vertrek krijgt hij provisie voor orders die aan zijn werk te danken zijn of al binnen waren, en zijn opvolger dan niet**, tenzij verdelen billijk is. -/
theorem art7_688_naEinde (b : Bool) : let v : Vertegenwoordigingsafspraak := { contract := ⟨.werk .dienst true .onbepaald, .geld⟩ }; let eigen : Provisiegrond := { tussenkomst := true }; let p (o : Provisieorder) := art7_688_provisie v o 1; let werk : Naprovisie := { hoofdzakelijkDoorWerk := true, binnenRedelijkeTermijn := true }
    p { moment := .naEinde werk } = true ∧ p { moment := .naEinde { werk with binnenRedelijkeTermijn := false } } = false ∧ p { moment := .naEinde { werk with hoofdzakelijkDoorWerk := false } } = false ∧ p { moment := .naEinde { bestellingVoorEinde := true, grond := eigen } } = true ∧ p { moment := .naEinde { bestellingVoorEinde := true } } = false ∧
    p { moment := .naEinde { grond := eigen } } = false ∧ p { moment := .tijdens eigen, voorganger := some werk, billijkVerdeeld := b } = b ∧ p { moment := .tijdens eigen, voorganger := some {}, billijkVerdeeld := b } = true := by cases b <;> decide

/-- **Zwijgt de patroon een maand over een order, dan is de provisie verdiend**, ook als hij de order nooit uitvoert. Weigert hij op tijd, dan niet. Bij een order van 31 januari loopt die maand tot en met 28 februari. Is een kortere termijn afgesproken, dan geldt die. Wie meer deed dan bemiddelen, heeft er niets aan. -/
theorem art7_688_zwijgen : let v : Vertegenwoordigingsafspraak := { contract := ⟨.werk .dienst true .onbepaald, .geld⟩ }; let d (m t : Nat) := Datum.nr ⟨2027, m, t⟩; let p (m : Ordermelding) (op : Dag) := art7_688_provisie v { moment := .tijdens { tussenkomst := true }, gesloten := false, melding := some m } op; let m : Ordermelding := { medegedeeldOp := d 1 31 }
    p m (d 2 28) = false ∧ p m (d 3 1) = true ∧ p { m with reactie := some (d 2 28) } (d 3 1) = false ∧ p { m with reactie := some (d 3 1) } (d 3 1) = true ∧ p { m with termijnTot := some (d 2 10) } (d 2 11) = true ∧ p { m with alleenBemiddeld := false } (d 3 1) = false ∧
    art7_688_provisie v { moment := .tijdens { tussenkomst := true }, gesloten := false } (d 3 1) = false := by decide +kernel

/-! ## Loon over de tijd na een onregelmatig einde (art. 7:689) -/

/-- Wat de rechter aan provisie per maand aanhoudt, en waarmee hij rekening hield. -/
@[artikel "7:689"]
structure Provisieschatting where
  /-- In centen per maand. -/
  perMaand : Nat
  /-- "de in de voorafgaande tijd verdiende provisie" -/
  verdiendeProvisie : Bool := true
  /-- "alle andere ter zake in acht te nemen factoren" -/
  andereFactoren : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:689: het loon waarmee voor de tijd na het einde wordt gerekend: het vaste deel en de geschatte provisie. `none`: er is niet met alles rekening gehouden wat het artikel noemt, met dezelfde woorden als art. 7:435 lid 2 voor de handelsagent. -/
@[artikel "7:689"]
def Provisieschatting.loon (p : Provisieschatting) (vast : List (Loonvorm × Nat)) : Option (List (Loonvorm × Nat)) := if art7_435_lid2_factoren p.verdiendeProvisie p.andereFactoren then some ((.geld, p.perMaand) :: vast) else none

/-- Art. 7:689 met 7:672 lid 11 en 12: wat wie te vroeg opzegt betaalt, in delen van een cent. `billijk`: waartoe de rechter wil matigen; de grens daarbij rekent met hetzelfde loon. -/
@[artikel "7:689", artikel "7:672" 11, artikel "7:672" 12]
def Opzeghandeling.vergoedingMetProvisie (h : Opzeghandeling) (vast : List (Loonvorm × Nat)) (p : Provisieschatting) (billijk : Option Nat := none) : Option Nat := (p.loon vast).map fun l => h.teBetalen (inGeldVastgesteld l) billijk

/-- Art. 7:689 met 7:677: de vergoeding van wie door opzet of schuld de dringende reden gaf (lid 2, 3 en 5), of van wie een contract afbrak dat niet tussentijds kan worden opgezegd (lid 4 en 6). In `z.loon` staat het vaste deel. `billijk`: wat de rechter billijk vindt. Ook `none` als het einde van het contract niet bekend is. -/
@[artikel "7:689", artikel "7:677" 3, artikel "7:677" 4, artikel "7:677" 5]
def Staandevoetzaak.vergoedingMetProvisie (z : Staandevoetzaak) (p : Provisieschatting) (billijk : Option Nat := none) (vernietigd : Bool := false) : Option Nat :=
  (p.loon z.loon).bind fun l => let m := { z with loon := l }; if z.doorSchuld then m.vergoedingLid2 billijk else m.vergoedingLid4 billijk vernietigd

/-- **De provisie telt gewoon mee als loon**, naast het vaste deel. Wie de provisie of een andere factor vergeet, heeft het bedrag niet goed vastgesteld. -/
theorem art7_689_optelling (h : Opzeghandeling) (vast : List (Loonvorm × Nat)) (n : Nat) (a : Bool) (b : Option Nat) :
    h.vergoedingMetProvisie vast { perMaand := n } b = some (h.teBetalen (n + inGeldVastgesteld vast) b) ∧
    h.vergoedingMetProvisie vast { perMaand := n, verdiendeProvisie := false, andereFactoren := a } b = none ∧ h.vergoedingMetProvisie vast { perMaand := n, verdiendeProvisie := a, andereFactoren := false } b = none := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases a <;> rfl

/-- **Een verkoper met € 1.000 vast en € 2.000 provisie per maand die twee maanden te vroeg wordt ontslagen, krijgt € 6.000.** Met € 1.100 vast en € 2.000 provisie is hij € 10.900 kwijt als hij op 15 januari door zijn eigen schuld op staande voet wordt ontslagen: het loon tot en met 30 april. -/
theorem art7_689_bedragen : let h : Opzeghandeling := { geval := voorbeeldOpzegging .werkgever ⟨2016, 1, 1⟩ ⟨2026, 1, 15⟩, tegen := Datum.nr ⟨2026, 2, 28⟩ }
    h.vergoedingMetProvisie [(.geld, 100000)] { perMaand := 200000 } = some (600000 * loonnoemer) ∧
    { voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2016, 1, 1⟩ } true with loon := [(.geld, 110000)] }.vergoedingMetProvisie { perMaand := 200000 } = some (1090000 * loonnoemer) := by decide +kernel

/-- **Wie een jaarcontract zonder goede reden afbreekt, betaalt ook de provisie tot het einde, en de grens bij matigen telt haar mee.** Met € 1.100 vast en € 2.000 provisie is dat € 35.700, en de rechter kan niet onder drie maanden van € 3.100. Vernietigt hij het ontslag, dan is er niets.
Gaf een verkoper met tien dienstjaren zelf de reden, dan kan de rechter niet onder het loon over de wettelijke opzegtermijn, en bij te vroeg opzeggen niet onder drie maanden. -/
theorem art7_689_lid4_matigen : let p : Provisieschatting := { perMaand := 200000 }; let met (z : Staandevoetzaak) := { z with loon := [(.geld, 110000)] }; let jaar := met (voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false); let schuld := met (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2016, 1, 1⟩ } true)
    jaar.vergoedingMetProvisie p = some (3570000 * loonnoemer) ∧ jaar.vergoedingMetProvisie p (some 0) = some (930000 * loonnoemer) ∧ jaar.vergoedingMetProvisie p (some 0) true = some 0 ∧ jaar.vergoedingMetProvisie { p with verdiendeProvisie := false } = none ∧ schuld.vergoedingMetProvisie p (some 0) = some (1090000 * loonnoemer) ∧
    ({ geval := { voorbeeldOpzegging .werknemer ⟨2024, 1, 1⟩ ⟨2026, 1, 15⟩ with afspraken := { werkgever := some { maanden := 12 }, werknemer := some { maanden := 6 } } }, tegen := Datum.nr ⟨2026, 1, 31⟩ } : Opzeghandeling).vergoedingMetProvisie [(.geld, 110000)] p (some 0) = some (930000 * loonnoemer) := by decide +kernel

/-- **"In afwijking van artikel 618".** Wie alleen provisie krijgt, heeft geen vastgesteld bedrag per maand. Art. 7:618 zou dan kijken naar het gebruikelijke loon op de dag van het contract, wat hij daarna ook verdiende. Art. 7:689 kijkt naar wat hij verdiende. -/
theorem art7_689_afwijking_618 (gebruikelijk : Nat) (gesloten : Dag) (b n : Nat) (h : Opzeghandeling) : h.vergoeding (art7_618_loon none (fun _ => some gebruikelijk) gesloten b) = h.vergoeding gebruikelijk ∧
    h.vergoedingMetProvisie [] { perMaand := n } = some (h.vergoeding n) := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
