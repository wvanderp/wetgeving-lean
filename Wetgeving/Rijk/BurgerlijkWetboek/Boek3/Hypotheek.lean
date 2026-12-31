import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 4: hypotheek (art. 3:260–3:275)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Rangrecht.gaatVoor` bepaalt de rang van hypotheken en andere beperkte rechten uit de inschrijving (art. 3:21), de voorrang van de verkoper (art. 3:261) en rangwisseling (art. 3:262). `Huurbeding.inroepbaar` zegt wie een huurbeding tegen wie kan gebruiken (art. 3:264). `Executie.verdeling` verdeelt de opbrengst: kosten, hypotheken op volgorde tot wat zij dekken, de vergoeding voor een vervallen recht
meteen na de laatste hypotheek waartegen het niet kon worden ingeroepen (art. 3:264 lid 7), beslagleggers, en het overschot voor de eigenaar. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Vestiging (art. 3:260 en 3:263) -/

/-- Het bedrag in de akte (art. 3:260 lid 1, derde zin). -/
@[artikel "3:260" 1]
inductive Hypotheekbedrag where
  /-- "het bedrag … waarvoor de hypotheek wordt verleend". -/
  | vast (bedrag : Nat)
  /-- Staat het bedrag nog niet vast: "het maximumbedrag dat uit hoofde van de hypotheek op het goed kan worden verhaald". -/
  | hoogstens (maximum : Nat)
  deriving DecidableEq, Repr

/-- De volmacht van wie voor de hypotheekgever optreedt (art. 3:260 lid 3, en via lid 4 art. 3:89 lid 3). -/
@[artikel "3:260" 3, artikel "3:260" 4]
structure Hypotheekvolmacht where
  /-- Lid 3: "bij authentieke akte verleende volmacht". -/
  authentiek : Bool := true
  /-- Art. 3:89 lid 3: nauwkeurig vermeld in de hypotheekakte. -/
  nauwkeurigVermeld : Bool := true
  deriving DecidableEq, Repr

/-- De hypotheekakte (art. 3:260 lid 1 en 3), met wat de algemene regels voor vestiging verder vragen (lid 4). -/
@[artikel "3:260" 1, artikel "3:260" 3, artikel "3:260" 4]
structure Hypotheekakte where
  goed : Goed
  notarieelTussenPartijen : Bool := true
  /-- Een aanduiding van de vordering of van de feiten waaruit die blijkt. -/
  vorderingAangeduid : Bool := true
  bedrag : Option Hypotheekbedrag
  /-- De hypotheekhouder koos woonplaats in Nederland. -/
  woonplaatsGekozen : Bool := true
  /-- Trad voor de hypotheekgever een gevolmachtigde op, dan diens volmacht. -/
  volmacht : Option Hypotheekvolmacht := none
  /-- Lid 4 met art. 3:89 lid 3 ("een der partijen"): trad voor de hypotheekhouder een gevolmachtigde op, dan of die volmacht nauwkeurig in de akte is vermeld. Authentiek hoeft zij niet te zijn: lid 3 gaat over de hypotheekgever. -/
  volmachtHouderVermeld : Option Bool := none
  ingeschreven : Bool := true
  /-- Lid 4 met art. 3:84 en 3:98: de titel, zoals de afspraak met de bank om hypotheek te geven. -/
  titel : Overdrachtstitel := {}
  /-- Lid 4 met art. 3:89 lid 2: de titel is nauwkeurig vermeld. -/
  titelNauwkeurig : Bool := true
  /-- Lid 4 met art. 3:84: de hypotheekgever is bevoegd over het goed te beschikken. -/
  bevoegd : Bool := true
  /-- Lid 4 met art. 3:83 en 3:228: wat zich tegen de vestiging kan verzetten, met de dag; `none`: niets bijzonders. -/
  overdraagbaarheid : Option (Overdraagbaarheid × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 3:89 lid 3, via art. 3:260 lid 4: zijn alle volmachten nauwkeurig vermeld, die van de hypotheekgever en die van de hypotheekhouder? `none`: er trad geen gevolmachtigde op. -/
@[artikel "3:260" 4]
def Hypotheekakte.volmachtenVermeld (h : Hypotheekakte) : Option Bool := match h.volmacht.map (·.nauwkeurigVermeld), h.volmachtHouderVermeld with
  | some gever, some houder => some (gever && houder)
  | some b, none | none, some b => some b
  | none, none => none

/-- Art. 3:260 lid 4: de vestiging volgens de algemene regels van art. 3:84, 3:89 en 3:98. -/
@[artikel "3:260" 4]
def Hypotheekakte.alsVestiging (h : Hypotheekakte) : Overdracht :=
  { goed := .beperktRecht .hypotheek h.goed, handeling := .vestiging, titel := h.titel, bevoegd := h.bevoegd, overdraagbaarheid := h.overdraagbaarheid,
    levering := if h.notarieelTussenPartijen && h.ingeschreven then .akteEnInschrijving else .akte, akte := { titelNauwkeurig := h.titelNauwkeurig, volmachtNauwkeurig := h.volmachtenVermeld } }

/-- Art. 3:260 lid 1, 3 en 4: is de hypotheek gevestigd? Leeskeuze: elk vereiste dat "moet", telt voor de geldigheid mee. Andere lezing: de woonplaatskeuze is een ordevoorschrift zonder nietigheid. -/
@[artikel "3:260" 1, artikel "3:260" 3, artikel "3:260" 4]
def Hypotheekakte.gevestigd (h : Hypotheekakte) (titelVernietigd : Bool := false) : Bool :=
  h.vorderingAangeduid && h.bedrag.isSome && h.woonplaatsGekozen && h.volmacht.all (·.authentiek) && h.alsVestiging.geldig titelVernietigd

/-- **Zonder bedrag of maximum geen hypotheek.** Latere schuldeisers moeten in het register kunnen zien wat er voorgaat. -/
theorem art3_260_bedrag (h : Hypotheekakte) (hb : h.bedrag = none) (v : Bool) : h.gevestigd v = false := by simp [Hypotheekakte.gevestigd, hb]

/-- **Een perfecte akte helpt niet als de gever niets over het huis te zeggen had.** Ook een nietige titel, of een vernietigde, en elk ontbrekend vereiste houdt de hypotheek tegen (lid 1 en 4). Op een fiets kan geen hypotheek rusten. -/
theorem art3_260_vereisten : let h : Hypotheekakte := { goed := voorbeeldGrond, bedrag := some (.vast 100) }
    h.gevestigd = true ∧ { h with bedrag := some (.hoogstens 100) }.gevestigd = true ∧ { h with bevoegd := false }.gevestigd = false ∧ { h with titel := { geldigheid := .nietig } }.gevestigd = false ∧ { h with titel := { geldigheid := .vernietigbaar } }.gevestigd = true ∧
    { h with titel := { geldigheid := .vernietigbaar } }.gevestigd true = false ∧ { h with titelNauwkeurig := false }.gevestigd = false ∧ { h with notarieelTussenPartijen := false }.gevestigd = false ∧ { h with ingeschreven := false }.gevestigd = false ∧
    { h with vorderingAangeduid := false }.gevestigd = false ∧ { h with woonplaatsGekozen := false }.gevestigd = false ∧ { h with goed := voorbeeldFiets }.gevestigd = false ∧
    { h with overdraagbaarheid := some (.vordering false (some { gemaaktOp := 5, strekking := .sluitVerpandingUit }), 5) }.gevestigd = false := by decide +kernel

/-- **Een volmacht om hypotheek te geven moet bij de notaris zijn verleend** (lid 3), en nauwkeurig in de akte staan (lid 4). Voor de levering bij verkoop van hetzelfde huis noemt art. 3:89 lid 3 alleen dat tweede. -/
theorem art3_260_volmacht : let h : Hypotheekakte := { goed := voorbeeldGrond, bedrag := some (.vast 100) }
    { h with volmacht := some {} }.gevestigd = true ∧ { h with volmacht := some { authentiek := false } }.gevestigd = false ∧ { h with volmacht := some { nauwkeurigVermeld := false } }.gevestigd = false ∧
    { h with volmacht := some { authentiek := false } }.alsVestiging.geldig = true ∧ (let verkoop : Overdracht := { goed := voorbeeldGrond, levering := .akteEnInschrijving }; { verkoop with akte := { volmachtNauwkeurig := some true } }.geldig = true ∧ { verkoop with akte := { volmachtNauwkeurig := some false } }.geldig = false) := by decide +kernel

/-- **Ook wie voor de bank tekent, moet met zijn volmacht in de akte staan** (lid 4 met art. 3:89 lid 3), maar die volmacht hoeft niet van de notaris te komen. Treedt voor beide partijen iemand op, dan moeten beide volmachten zijn vermeld. -/
theorem art3_260_volmachtBank : let h : Hypotheekakte := { goed := voorbeeldGrond, bedrag := some (.vast 100) }; let g (gever : Option Bool) (houder : Option Bool) := { h with volmacht := gever.map ({ nauwkeurigVermeld := · }), volmachtHouderVermeld := houder }.gevestigd
    g none (some true) = true ∧ g none (some false) = false ∧ g (some true) (some true) = true ∧ g (some true) (some false) = false ∧ g (some false) (some true) = false ∧ g (some true) none = true ∧ g none none = true := by decide +kernel

/-- Art. 3:260 lid 2: de schuldenaar betaalt de kosten, tenzij anders is bedongen. -/
@[artikel "3:260" 2]
def art3_260_kostenSchuldenaar (andersBedongen : Bool) : Bool := !andersBedongen

/-- **De kosten van de hypotheek zijn voor wie het geld leent**, ook als een ander zijn huis verbindt, tenzij iets anders is afgesproken. -/
theorem art3_260_kosten : art3_260_kostenSchuldenaar false = true ∧ art3_260_kostenSchuldenaar true = false := by decide

/-- Art. 3:263 lid 2: een beding voor meer dan drie jaar rente zonder maximumbedrag is nietig. -/
@[artikel "3:263" 2]
def art3_263_rentebeding (jaren : Nat) (maximumVermeld : Bool) : Geldigheid := if decide (3 < jaren) && !maximumVermeld then .nietig else .geldig

/-- Wat de hypotheekakte over rente bepaalt (art. 3:263). -/
@[artikel "3:263" 1, artikel "3:263" 2]
structure Rentebepaling where
  /-- Over hoeveel jaar de hypotheek rente dekt; nul: geen. -/
  jaren : Nat
  /-- Ook rente krachtens overeenkomst, en niet alleen die krachtens de wet. -/
  ookOvereengekomen : Bool := true
  maximumbedrag : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 3:263: voor hoeveel dekt een hypotheek deze vordering? Naast de hoofdsom drie jaar rente "krachtens de wet"; rente krachtens overeenkomst alleen als de akte dat bepaalt, anders dan bij pand (`art3_244_dekking`). Een beding over meer dan drie jaar zonder maximumbedrag is nietig (lid 2). Leeskeuze: dan geldt lid 1, alsof er niets was bepaald.
Andere lezing: het beding blijft voor drie jaar staan. Beide leden gaan over bepaalde vorderingen; dekt de hypotheek alles wat de schuldenaar schuldig wordt, dan beslist de akte. -/
@[artikel "3:263" 1, artikel "3:263" 2]
def art3_263_dekking (hoofdsom : Nat) (r : Zekerheidsrente) (bepaaldeVordering : Bool := true) (akte : Option Rentebepaling := none) : Nat :=
  hoofdsom + match akte.filter fun a => !bepaaldeVordering || art3_263_rentebeding a.jaren a.maximumbedrag.isSome == .geldig with
    | none => if bepaaldeVordering then r.wettelijk * min r.jaren 3 else 0
    | some a => let rente := (r.wettelijk + if a.ookOvereengekomen then r.overeengekomen else 0) * min r.jaren a.jaren; a.maximumbedrag.elim rente (min rente)

/-- **De afgesproken rente over een lening is met pand vanzelf gedekt, met hypotheek alleen als de akte het zegt** (art. 3:244 tegenover 3:263 lid 1). Wettelijke rente is bij allebei drie jaar gedekt. -/
theorem art3_263_tegenoverPand (h o w : Nat) : let r : Zekerheidsrente := { overeengekomen := o, jaren := 3 }; let wet : Zekerheidsrente := { wettelijk := w, jaren := 5 }
    art3_244_dekking h r = h + o * 3 ∧ art3_263_dekking h r = h ∧ art3_263_dekking h r true (some { jaren := 3 }) = h + o * 3 ∧ art3_263_dekking h wet = art3_244_dekking h wet ∧ art3_263_dekking h wet = h + w * 3 := by
  simp [art3_244_dekking, art3_263_dekking, art3_263_rentebeding, Option.filter]

/-- **Vijf jaar rente bedingen zonder maximumbedrag helpt de bank niet, met een maximumbedrag wel, tot dat bedrag** (art. 3:263 lid 2). Drie jaar mag zonder maximum. De akte kan de rente ook uitsluiten. Bij een hypotheek voor alles wat de klant schuldig wordt, geldt alleen de akte. -/
theorem art3_263_vijfJaar : let r : Zekerheidsrente := { overeengekomen := 10, wettelijk := 7, jaren := 5 }; let met (a : Rentebepaling) := art3_263_dekking 1000 r true (some a)
    art3_263_dekking 1000 r = 1021 ∧ met { jaren := 5 } = 1021 ∧ met { jaren := 4 } = 1021 ∧ met { jaren := 5, maximumbedrag := some 60 } = 1060 ∧ met { jaren := 5, maximumbedrag := some 100 } = 1085 ∧ met { jaren := 3 } = 1051 ∧ met { jaren := 3, ookOvereengekomen := false } = 1021 ∧ met { jaren := 0 } = 1000 ∧
    art3_263_dekking 1000 r false = 1000 ∧ art3_263_dekking 1000 r false (some { jaren := 5 }) = 1085 ∧ art3_263_rentebeding 3 false = .geldig ∧ art3_263_rentebeding 4 false = .nietig ∧ art3_263_rentebeding 4 true = .geldig := by decide

/-! ## Rang (art. 3:261 en 3:262) -/

/-- Wat is afgesproken over een hypotheek voor de onbetaalde koopprijs (art. 3:261 lid 1), of voor wat iemand na een verdeling aan de andere deelgenoten schuldig is of mocht worden (lid 2). -/
@[artikel "3:261" 1, artikel "3:261" 2]
structure Koopsombeding where
  /-- Bedongen bij de koopovereenkomst, of bij de verdeling. -/
  bedongen : Bool := true
  inLeveringsakteVermeld : Bool := true
  /-- Het tijdstip waarop de leveringsakte is ingeschreven. -/
  leveringIngeschreven : Nat
  deriving DecidableEq, Repr

/-- Een hypotheek of ander beperkt recht op het goed, met wat de rang bepaalt (art. 3:21, 3:261 en 3:262). -/
@[artikel "3:261" 1, artikel "3:261" 2, artikel "3:262" 1, artikel "3:262" 2]
structure Rangrecht where
  /-- Het nummer van dit recht. Eén houder kan er meer hebben, elk met een eigen rang. -/
  nummer : Nat
  houder : String
  soort : Recht := .hypotheek
  inschrijving : Inschrijving
  /-- Art. 3:261: is het een hypotheek voor de koopprijs of een schuld uit verdeling, dan wat daarover is afgesproken. -/
  koopsombeding : Option Koopsombeding := none
  /-- Art. 3:261 lid 1: ontleend aan de koper, of bij een verdeling aan wie het goed is toegedeeld. Een recht dat de verkoper nog verleende, is dat niet. -/
  aanKoperOntleend : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:261: geeft dit artikel `a` voorrang boven `b`? `a` is de bedongen en in de leveringsakte vermelde hypotheek, tegelijk met die akte ingeschreven; `b` is aan de koper ontleend en op hetzelfde tijdstip ingeschreven. Het hoeft geen hypotheek te zijn: "alle andere aan de koper ontleende rechten". -/
@[artikel "3:261" 1, artikel "3:261" 2]
def Rangrecht.koopsomvoorrang (a b : Rangrecht) : Bool :=
  a.soort == .hypotheek && a.koopsombeding.any (fun k => k.bedongen && k.inLeveringsakteVermeld && k.leveringIngeschreven == a.inschrijving.tijdstip) && b.aanKoperOntleend && a.inschrijving.tijdstip == b.inschrijving.tijdstip

/-- Rangwisseling (art. 3:262): een bepaling over twee rechten op hetzelfde goed. Zij geldt voor dat ene paar, niet voor alles wat de twee houders verder hebben. -/
@[artikel "3:262" 1, artikel "3:262" 2]
structure Rangwisseling where
  /-- Het nummer van het recht dat voorgaat. -/
  hoger : Nat
  /-- Het nummer van het recht dat achteruitgaat. -/
  lager : Nat
  notarieel : Bool := true
  ingeschreven : Bool := true
  /-- Uit de akte blijkt dat de gerechtigde tot `lager` toestemt. -/
  toestemmingLager : Bool := true
  deriving DecidableEq, Repr

@[artikel "3:262" 1]
def Rangwisseling.geldig (r : Rangwisseling) : Bool := r.notarieel && r.ingeschreven && r.toestemmingLager

/-- Gaat deze wisseling over `a` en `b`? Tussen twee hypotheken (lid 1), of tussen een hypotheek en een ander beperkt recht (lid 2); twee andere rechten kunnen niet zo wisselen. -/
@[artikel "3:262" 1, artikel "3:262" 2]
def Rangwisseling.betreft (r : Rangwisseling) (a b : Rangrecht) : Bool :=
  (a.soort == .hypotheek || b.soort == .hypotheek) && ((r.hoger == a.nummer && r.lager == b.nummer) || (r.hoger == b.nummer && r.lager == a.nummer))

/-- Gaat `a` voor `b`? Eerst een geldige rangwisseling, dan de voorrang van art. 3:261, dan de gewone volgorde van art. 3:21. `none`: de wet beslist niet. `wissels` staan in de volgorde van inschrijving. Leeskeuze: spreken twee wisselingen over hetzelfde paar elkaar tegen, dan telt de laatste, want daarin stemde de ander weer toe. Hebben beide
rechten de voorrang van art. 3:261, dan beslist art. 3:21. Leeskeuze: twee zulke rechten van verschillende houders die dezelfde rang zouden krijgen, zijn onverenigbaar in de zin van art. 3:21 lid 2.
De uitkomst geldt tussen twee rechten. Gaat C met toestemming van A voor A, maar niet voor B die ertussen staat, dan ontstaat een kring (C voor A, A voor B, B voor C); daar geeft de wet geen volgorde voor, en `Executie` kan er niet mee rekenen. -/
@[artikel "3:261" 1, artikel "3:261" 2, artikel "3:262" 1, artikel "3:262" 2]
def Rangrecht.gaatVoor (a b : Rangrecht) (wissels : List Rangwisseling := []) : Option Bool :=
  match (wissels.filter fun r => r.geldig && r.betreft a b).getLast? with
  | some r => some (r.hoger == a.nummer)
  | none =>
    if a.koopsomvoorrang b && !b.koopsomvoorrang a then some true
    else if b.koopsomvoorrang a && !a.koopsomvoorrang b then some false
    else a.inschrijving.gaatVoor b.inschrijving (onverenigbaar := true) (verschillendePersonen := a.houder != b.houder)

/-- **Twee rechten kunnen niet allebei voorgaan**, ook niet na wisselingen heen en terug. -/
theorem art3_262_asymmetrisch (a b : Rangrecht) (w : List Rangwisseling) (hn : a.nummer ≠ b.nummer) (h : a.gaatVoor b w = some true) : b.gaatVoor a w = some false := by
  have hs : (fun r : Rangwisseling => r.geldig && r.betreft b a) = fun r => r.geldig && r.betreft a b := by
    funext r; simp only [Rangwisseling.betreft]; rw [Bool.or_comm (b.soort == _), Bool.or_comm (r.hoger == b.nummer && _)]
  have hv : (b.houder != a.houder) = (a.houder != b.houder) := by rw [bne_comm]
  unfold Rangrecht.gaatVoor at h ⊢
  rw [hs, hv]
  cases hw : (w.filter fun r => r.geldig && r.betreft a b).getLast? with
  | some r => simp only [hw, Option.some.injEq, beq_iff_eq] at h ⊢; simp [h, hn]
  | none =>
    simp only [hw] at h ⊢
    cases ha : a.koopsomvoorrang b <;> cases hb : b.koopsomvoorrang a <;> simp [ha, hb] at h ⊢ <;> exact Inschrijving.gaatVoor_asymmetrisch _ _ _ _ h

/-- **Wie het eerst inschrijft gaat voor**, ook als de andere akte ouder is, en ook boven een hypotheek voor de koopprijs die later is ingeschreven. -/
theorem art3_21_eersteInschrijving (a b : Rangrecht) (h : a.inschrijving.tijdstip < b.inschrijving.tijdstip) : a.gaatVoor b = some true ∧ b.gaatVoor a = some false := by
  have hne : a.inschrijving.tijdstip ≠ b.inschrijving.tijdstip := Nat.ne_of_lt h
  simp [Rangrecht.gaatVoor, Rangrecht.koopsomvoorrang, Inschrijving.gaatVoor, hne, Ne.symm hne, h, Nat.le_of_lt h]

/-- **De verkoper die op zijn geld wacht, gaat voor de bank van de koper**, als hij tegelijk inschrijft, ook met een latere akte. Dat geldt ook tegenover een vruchtgebruik dat de koper gaf, maar niet tegenover een hypotheek die de verkoper zelf nog verleende. Is het niet bedongen, niet in de leveringsakte vermeld of niet tegelijk met die akte
ingeschreven, dan beslist de oudste akte. -/
theorem art3_261_verkoper : let v : Rangrecht := { nummer := 1, houder := "verkoper", inschrijving := { tijdstip := 9, akteDag := 5 }, koopsombeding := some { leveringIngeschreven := 9 } }; let b : Rangrecht := { nummer := 2, houder := "bank", inschrijving := { tijdstip := 9, akteDag := 4 } }
    v.gaatVoor b = some true ∧ b.gaatVoor v = some false ∧ v.gaatVoor { b with soort := .vruchtgebruik } = some true ∧ v.gaatVoor { b with aanKoperOntleend := false } = some false ∧ { v with koopsombeding := none }.gaatVoor b = some false ∧
    { v with koopsombeding := some { leveringIngeschreven := 9, bedongen := false } }.gaatVoor b = some false ∧ { v with koopsombeding := some { leveringIngeschreven := 9, inLeveringsakteVermeld := false } }.gaatVoor b = some false ∧ { v with koopsombeding := some { leveringIngeschreven := 8 } }.gaatVoor b = some false ∧
    { v with koopsombeding := some { leveringIngeschreven := 10 } }.gaatVoor b = some false ∧ { v with soort := .vruchtgebruik }.gaatVoor b = some false ∧ v.gaatVoor { b with koopsombeding := some { leveringIngeschreven := 9 } } = some false ∧ v.gaatVoor { b with inschrijving := { tijdstip := 8, akteDag := 4 } } = some false := by decide

/-- **Niemand zakt in rang zonder eigen toestemming**, en zonder notariële akte of inschrijving wisselt er niets. -/
theorem art3_262_toestemming (r : Rangwisseling) (h : r.toestemmingLager = false ∨ r.notarieel = false ∨ r.ingeschreven = false) (a b : Rangrecht) : a.gaatVoor b [r] = a.gaatVoor b := by rcases h with h | h | h <;> simp [Rangrecht.gaatVoor, Rangwisseling.geldig, h]

/-- **Een wissel geldt voor de hypotheek die erin staat, niet voor alles van dezelfde bank.** A heeft hypotheek 1 en 3, B heeft 2 en 4. Stemt A ermee in dat 2 boven 1 gaat, dan blijft 3 voor 4 gaan. Wisselen zij later terug, dan telt de laatste akte. -/
theorem art3_262_eenPaar : let h (n : Nat) (s : String) : Rangrecht := { nummer := n, houder := s, inschrijving := { tijdstip := n, akteDag := n } }; let w : List Rangwisseling := [{ hoger := 2, lager := 1 }]
    (h 1 "A").gaatVoor (h 2 "B") = some true ∧ (h 1 "A").gaatVoor (h 2 "B") w = some false ∧ (h 2 "B").gaatVoor (h 1 "A") w = some true ∧ (h 3 "A").gaatVoor (h 4 "B") w = some true ∧ (h 1 "A").gaatVoor (h 4 "B") w = some true ∧ (h 2 "B").gaatVoor (h 3 "A") w = some true ∧ (h 3 "A").gaatVoor (h 2 "B") w = some false ∧
    (h 1 "A").gaatVoor (h 2 "B") (w ++ [{ hoger := 1, lager := 2 }]) = some true ∧ (h 2 "B").gaatVoor (h 1 "A") (w ++ [{ hoger := 1, lager := 2 }]) = some false := by decide

/-- **Een hypotheek uit 2021 kan met een ouder vruchtgebruik van plaats wisselen** (lid 2); twee rechten die geen van beide hypotheek zijn, kunnen dat niet. -/
theorem art3_262_vruchtgebruik : let v : Rangrecht := { nummer := 1, houder := "weduwe", soort := .vruchtgebruik, inschrijving := { tijdstip := 2020, akteDag := 1 } }; let h : Rangrecht := { nummer := 2, houder := "bank", inschrijving := { tijdstip := 2021, akteDag := 2 } }; let w : List Rangwisseling := [{ hoger := 2, lager := 1 }]
    h.gaatVoor v = some false ∧ h.gaatVoor v w = some true ∧ v.gaatVoor h w = some false ∧ { h with soort := .erfpacht }.gaatVoor v w = some false := by decide

/-- Een ingeschreven hypotheek, met wat zij dekt (art. 3:260 lid 1 en 3:263). -/
@[artikel "3:260" 1, artikel "3:263" 1]
structure Hypotheekrecht extends Rangrecht where
  /-- De openstaande hoofdsom, met kosten voor zover die gedekt zijn. -/
  hoofdsom : Nat
  rente : Zekerheidsrente := { jaren := 0 }
  /-- Voor een of meer bepaalde vorderingen, en niet voor alles wat de schuldenaar schuldig wordt. -/
  bepaaldeVordering : Bool := true
  /-- Wat de akte over rente bepaalt. -/
  renteInAkte : Option Rentebepaling := none
  bedrag : Hypotheekbedrag
  deriving DecidableEq, Repr

/-- De rang van een hypotheek tegenover een andere (`Rangrecht.gaatVoor`). -/
@[artikel "3:261" 1, artikel "3:262" 1]
def Hypotheekrecht.gaatVoor (a b : Hypotheekrecht) (wissels : List Rangwisseling := []) : Option Bool := a.toRangrecht.gaatVoor b.toRangrecht wissels

/-- Wat een hypotheek hoogstens dekt. Bij een vast bedrag de hoofdsom tot dat bedrag, en daarbovenop de rente van art. 3:263; bij een maximumbedrag alles samen tot dat maximum, want meer kan niet "uit hoofde van de hypotheek op het goed … worden verhaald". Leeskeuze: dat maximum van de akte is ook een "vermelding van een maximumbedrag" in art. 3:263 lid 2, zodat een beding over meer dan drie jaar rente dan geldig is.
Andere lezing: lid 2 vraagt een eigen maximum voor de rente; dan is dat beding nietig en geldt lid 1. -/
@[artikel "3:260" 1, artikel "3:263" 1]
def Hypotheekrecht.gedekt (h : Hypotheekrecht) : Nat := match h.bedrag with
  | .vast b => art3_263_dekking (min h.hoofdsom b) h.rente h.bepaaldeVordering h.renteInAkte
  | .hoogstens m => min (art3_263_dekking h.hoofdsom h.rente h.bepaaldeVordering (h.renteInAkte.map fun a => { a with maximumbedrag := a.maximumbedrag.or (some m) })) m

/-- **Staat er een maximum in de akte, dan mag de bank vijf jaar contractrente bedingen**; bij een vast bedrag zonder maximum is dat beding nietig (art. 3:263 lid 2). Een eigen maximum voor de rente blijft gelden, en samen komt het nooit boven het maximum van de akte. -/
theorem art3_263_maximumVanAkte : let h : Hypotheekrecht := { nummer := 1, houder := "bank", inschrijving := { tijdstip := 1, akteDag := 1 }, hoofdsom := 100000, rente := { overeengekomen := 5000, jaren := 5 }, renteInAkte := some { jaren := 5 }, bedrag := .hoogstens 200000 }
    h.gedekt = 125000 ∧ { h with bedrag := .vast 100000 }.gedekt = 100000 ∧ { h with bedrag := .hoogstens 110000 }.gedekt = 110000 ∧ { h with renteInAkte := some { jaren := 5, maximumbedrag := some 8000 } }.gedekt = 108000 ∧ { h with renteInAkte := some { jaren := 3 } }.gedekt = 115000 ∧ { h with renteInAkte := none }.gedekt = 100000 := by decide

/-- **Bij een vast bedrag van 100.000 is drie jaar wettelijke rente ook gedekt, bij een maximum van 100.000 niet.** Van een hogere hoofdsom telt alleen het bedrag uit de akte. -/
theorem art3_260_vastOfMaximum : let h : Hypotheekrecht := { nummer := 1, houder := "bank", inschrijving := { tijdstip := 1, akteDag := 1 }, hoofdsom := 100000, rente := { wettelijk := 5000, jaren := 4 }, bedrag := .vast 100000 }
    h.gedekt = 115000 ∧ { h with bedrag := .hoogstens 100000 }.gedekt = 100000 ∧ { h with bedrag := .hoogstens 110000 }.gedekt = 110000 ∧ { h with bedrag := .hoogstens 200000 }.gedekt = 115000 ∧ { h with hoofdsom := 120000 }.gedekt = 115000 ∧ { h with hoofdsom := 80000 }.gedekt = 95000 ∧
    { h with renteInAkte := some { jaren := 0 } }.gedekt = 100000 ∧ { h with bepaaldeVordering := false }.gedekt = 100000 ∧ { h with bedrag := .hoogstens 200000, renteInAkte := some { jaren := 0 } }.gedekt = 100000 ∧ { h with bedrag := .hoogstens 200000, bepaaldeVordering := false }.gedekt = 100000 := by decide

/-- **Meer dan het maximum uit de akte dekt de hypotheek nooit**: is de schuld hoger, dan deelt de bank voor de rest niet met voorrang mee. -/
theorem art3_260_maximum (h : Hypotheekrecht) (m : Nat) (hm : h.bedrag = .hoogstens m) : h.gedekt ≤ m := by simp only [Hypotheekrecht.gedekt, hm]; exact Nat.min_le_right _ _

/-! ## Huurbeding en andere bedingen (art. 3:264–3:267a) -/

/-- Wat het beding beperkt (art. 3:264 lid 1). Een akte kan er meer bevatten; toets elk onderdeel apart als een eigen `Huurbeding`, want lid 3, 4 en 5 gelden "voor zover". -/
@[artikel "3:264" 1]
inductive Bedingonderdeel where
  /-- Verhuren of verpachten zonder toestemming van de hypotheekhouder. -/
  | verhuren
  /-- De wijze waarop of de tijd gedurende welke kan worden verhuurd of verpacht. -/
  | wijzeOfTijd
  /-- Vooruitbetaling van huur- of pachtpenningen. -/
  | vooruitbetaling
  /-- Het recht op de huur- of pachtpenningen vervreemden of verpanden. -/
  | penningenVervreemdenOfVerpanden
  deriving DecidableEq, Repr

/-- Tegen wie het beding wordt ingeroepen (art. 3:264 lid 1). -/
@[artikel "3:264" 1]
inductive Bedingwederpartij where
  | latereVerkrijger
  /-- Ook de medehuurder (lid 8, `art3_264_wederpartij`). -/
  | huurderOfPachter
  /-- Aan wie het recht op de huur- of pachtpenningen werd vervreemd of verpand. -/
  | verkrijgerPenningen
  | ander
  deriving DecidableEq, Repr

/-- Wie het beding inroept (art. 3:264 lid 1). -/
@[artikel "3:264" 1]
inductive Bedinginroeper where
  | hypotheekhouder
  /-- De koper: na de uitwinning, als de bevoegdheid bij de verkoop nog aan de hypotheekhouder toekwam en deze de uitoefening blijkens de verkoopvoorwaarden aan hem overlaat. -/
  | koper (naUitwinning kwamNogToe inVoorwaardenOvergelaten : Bool)
  | ander
  deriving DecidableEq, Repr

@[artikel "3:264" 1]
def Bedinginroeper.mag : Bedinginroeper → Bool
  | .hypotheekhouder => true
  | .koper naUitwinning kwamNogToe overgelaten => naUitwinning && kwamNogToe && overgelaten
  | .ander => false

/-- Wat er wordt verhuurd of verpacht (art. 3:264 lid 3 en 4). -/
@[artikel "3:264" 3, artikel "3:264" 4]
inductive Verhuurgoed where
  | woonruimte | bedrijfsruimte | hoeve | losLand
  /-- Iets anders, zoals een kantoor, dat geen woon- of bedrijfsruimte in de zin van de huurtitel is. -/
  | ander
  deriving DecidableEq, Repr

/-- Lid 4: huur van woonruimte of bedrijfsruimte. -/
@[artikel "3:264" 4]
def Verhuurgoed.woonOfBedrijfsruimte (g : Verhuurgoed) : Bool := g == .woonruimte || g == .bedrijfsruimte

/-- Lid 3: hoeven of los land. -/
@[artikel "3:264" 3]
def Verhuurgoed.hoeveOfLosLand (g : Verhuurgoed) : Bool := g == .hoeve || g == .losLand

/-- Art. 3:264 lid 3, laatste zin: een beding dat verplicht een hoeve korter dan twaalf jaar of los land korter dan zes jaar te verpachten, is nietig. `hoogstensJaren`: hoelang hij volgens het beding ten hoogste mag verpachten. -/
@[artikel "3:264" 3]
def art3_264_pachtbeding (goed : Verhuurgoed) (hoogstensJaren : Nat) : Geldigheid := match goed with
  | .hoeve => if hoogstensJaren < 12 then .nietig else .geldig
  | .losLand => if hoogstensJaren < 6 then .nietig else .geldig
  | _ => .geldig

/-- Eén onderdeel van een huurbeding, met de omstandigheden waaronder het wordt ingeroepen (art. 3:264). -/
@[artikel "3:264" 1, artikel "3:264" 2, artikel "3:264" 3, artikel "3:264" 4, artikel "3:264" 5]
structure Huurbeding where
  goed : Verhuurgoed
  onderdeel : Bedingonderdeel := .verhuren
  /-- Lid 2: de verhuring of andere handeling is "in strijd met het beding". Heeft de hypotheekhouder toestemming gegeven, of verbiedt het beding haar niet, dan is er niets te vernietigen. -/
  inStrijdMetBeding : Bool := true
  /-- Lid 1: uitdrukkelijk in de hypotheekakte. -/
  uitdrukkelijkInAkte : Bool := true
  /-- Lid 2: de executie is aangezegd of overgenomen (art. 544 Rv). -/
  aangezegd : Bool := true
  /-- Lid 3 en 4: dit onderdeel is in strijd met dwingend recht over pacht, of over huur van woon- of bedrijfsruimte. -/
  strijdMetDwingendRecht : Bool := false
  /-- Lid 3: de grondkamer gaf de pachtovereenkomst bindend een inhoud die met het beding strijdt. -/
  grondkamerLegdeAndersOp : Bool := false
  /-- Lid 3: het beding kon niet worden nageleefd, omdat de grondkamer een wijziging die eraan voldeed heeft vernietigd. -/
  grondkamerVernietigdeWijziging : Bool := false
  /-- Lid 3: hoeveel jaar er volgens het beding ten hoogste mag worden verpacht; `none`: het beding zegt daar niets over. -/
  hoogstensJaren : Option Nat := none
  /-- Lid 4: al verhuurd ten tijde van de vestiging van de hypotheek. -/
  alVerhuurdBijVestiging : Bool := false
  /-- Lid 4: de nieuwe verhuring heeft ongewone, voor de hypotheekhouder meer bezwarende voorwaarden. -/
  ongewoneZwaardereVoorwaarden : Bool := false
  /-- Lid 5: het beroep leidt ertoe dat de huurder van woonruimte moet ontruimen. -/
  moetOntruimen : Bool := false
  /-- Lid 5: op de huur zijn art. 7:271 tot en met 7:277 van toepassing. -/
  huurbescherming : Bool := true
  /-- Lid 5: de voorzieningenrechter verleende verlof (`Executie.verlofVerleend`). -/
  verlof : Bool := false
  /-- Lid 5: de huurder stemde schriftelijk in met de vernietiging. -/
  schriftelijkIngestemd : Bool := false
  /-- Lid 5: de huur kwam na de bekendmaking van de executie (art. 516 Rv) tot stand. -/
  naBekendmakingGehuurd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:264 lid 3 en 4, eerste zin: heeft dit onderdeel werking? Lid 3 geldt voor hoeven en los land, lid 4 voor woon- en bedrijfsruimte. -/
@[artikel "3:264" 3, artikel "3:264" 4]
def Huurbeding.heeftWerking (h : Huurbeding) : Bool :=
  !(h.strijdMetDwingendRecht && (h.goed.hoeveOfLosLand || h.goed.woonOfBedrijfsruimte)) && !(h.goed.hoeveOfLosLand && (h.grondkamerLegdeAndersOp || h.grondkamerVernietigdeWijziging)) && h.hoogstensJaren.all fun j => art3_264_pachtbeding h.goed j == .geldig

/-- Art. 3:264 lid 4, tweede zin: beschermt dit de huurder? Alleen bij een beding dat de verhuur van woon- of bedrijfsruimte uitsluit, als die bij de vestiging al was verhuurd en er niet op ongewone, zwaardere voorwaarden opnieuw is verhuurd. -/
@[artikel "3:264" 4]
def Huurbeding.wasAlVerhuurd (h : Huurbeding) : Bool := h.onderdeel == .verhuren && h.goed.woonOfBedrijfsruimte && h.alVerhuurdBijVestiging && !h.ongewoneZwaardereVoorwaarden

/-- Art. 3:264 lid 5: is verlof van de voorzieningenrechter nodig? -/
@[artikel "3:264" 5]
def Huurbeding.verlofNodig (h : Huurbeding) : Bool := h.goed == .woonruimte && h.moetOntruimen && h.huurbescherming && !h.schriftelijkIngestemd && !h.naBekendmakingGehuurd

/-- Art. 3:264 lid 1 tot en met 5: kan `wie` dit onderdeel van het beding tegen `tegen` inroepen? -/
@[artikel "3:264" 1, artikel "3:264" 2, artikel "3:264" 3, artikel "3:264" 4, artikel "3:264" 5]
def Huurbeding.inroepbaar (h : Huurbeding) (wie : Bedinginroeper := .hypotheekhouder) (tegen : Bedingwederpartij := .huurderOfPachter) : Bool :=
  h.inStrijdMetBeding && h.uitdrukkelijkInAkte && wie.mag && tegen != .ander && h.aangezegd && h.heeftWerking && !(tegen == .huurderOfPachter && h.wasAlVerhuurd) && (!h.verlofNodig || h.verlof)

/-- **Wie met toestemming van de bank verhuurt, hoeft het huurbeding niet te vrezen, en zijn huurder ook niet.** Er is dan geen rechtshandeling in strijd met het beding (lid 1 en 2). -/
theorem art3_264_toestemming (h : Huurbeding) (w : Bedinginroeper) (t : Bedingwederpartij) (ht : h.inStrijdMetBeding = false) : h.inroepbaar w t = false ∧ { goed := .bedrijfsruimte, inStrijdMetBeding := true : Huurbeding }.inroepbaar = true := ⟨by simp [Huurbeding.inroepbaar, ht], by decide⟩

/-- **De koper van de veiling kan de huurder alleen wegsturen als de bank hem dat in de verkoopvoorwaarden overliet**, en als zij het zelf toen nog kon. Elk onderdeel werkt tegen latere kopers, huurders en wie de huur kocht of in pand kreeg, maar niet tegen anderen. Het moet uitdrukkelijk in de akte staan en de executie moet zijn aangezegd. -/
theorem art3_264_wieTegenWie (o : Bedingonderdeel) (a b c : Bool) : let h : Huurbeding := { goed := .bedrijfsruimte, onderdeel := o }
    h.inroepbaar (.koper a b c) = (a && b && c) ∧ h.inroepbaar .ander = false ∧ [Bedingwederpartij.latereVerkrijger, .huurderOfPachter, .verkrijgerPenningen, .ander].map (fun t => h.inroepbaar .hypotheekhouder t) = [true, true, true, false] ∧ { h with uitdrukkelijkInAkte := false }.inroepbaar = false ∧ { h with aangezegd := false }.inroepbaar = false := by
  cases o <;> cases a <;> cases b <;> cases c <;> decide

/-- **Een bewoner hoeft zonder verlof van de rechter niet weg**, tenzij hij schriftelijk instemde of pas na de aankondiging van de veiling huurde. Voor een vakantiehuis, waar de huurbescherming niet geldt, en voor een winkel is geen verlof nodig. -/
theorem art3_264_verlof : let h : Huurbeding := { goed := .woonruimte, moetOntruimen := true }
    h.inroepbaar = false ∧ { h with verlof := true }.inroepbaar = true ∧ { h with schriftelijkIngestemd := true }.inroepbaar = true ∧ { h with naBekendmakingGehuurd := true }.inroepbaar = true ∧ { h with huurbescherming := false }.inroepbaar = true ∧ { h with moetOntruimen := false }.inroepbaar = true ∧ { h with goed := .bedrijfsruimte }.inroepbaar = true := by decide

/-- **Wie er al woonde of zijn winkel had toen de bank de hypotheek nam, is bij een nieuwe verhuring in strijd met het beding veilig voor een verbod op verhuur**, tenzij de nieuwe huur ongewoon bezwarend is. Loopt de huur van vóór de hypotheek nog, dan is er geen handeling in strijd met het beding (`art3_264_toestemming`). Een verbod op vooruitbetaling, een beding over los land en een beroep tegen een latere koper houdt dat niet tegen. -/
theorem art3_264_zittendeHuurder (w : Bedinginroeper) : let h : Huurbeding := { goed := .bedrijfsruimte, alVerhuurdBijVestiging := true }
    h.inroepbaar w = false ∧ { h with goed := .woonruimte }.inroepbaar w = false ∧ { h with alVerhuurdBijVestiging := false }.inroepbaar = true ∧ { h with ongewoneZwaardereVoorwaarden := true }.inroepbaar = true ∧ { h with onderdeel := .vooruitbetaling }.inroepbaar = true ∧ { h with goed := .losLand }.inroepbaar = true ∧ { h with goed := .ander }.inroepbaar = true ∧
    h.inroepbaar .hypotheekhouder .latereVerkrijger = true := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;> cases w <;> simp [Huurbeding.inroepbaar, Huurbeding.wasAlVerhuurd, Verhuurgoed.woonOfBedrijfsruimte]

/-- **Een verbod om een hoeve langer dan elf jaar te verpachten is nietig, twaalf jaar kan wel**; bij los land ligt de grens bij zes. Dwingend huur- en pachtrecht gaat voor, en bij pacht ook wat de grondkamer besliste. De grondkamer gaat niet over een winkel, en op een kantoor zien lid 3 en 4 niet. -/
theorem art3_264_werking : let b (g : Verhuurgoed) : Huurbeding := { goed := g }; let jaren (g : Verhuurgoed) (j : Nat) := { b g with onderdeel := .wijzeOfTijd, hoogstensJaren := some j }.inroepbaar; let alle := [Verhuurgoed.woonruimte, .bedrijfsruimte, .hoeve, .losLand, .ander]
    jaren .hoeve 11 = false ∧ jaren .hoeve 12 = true ∧ jaren .losLand 5 = false ∧ jaren .losLand 6 = true ∧ jaren .bedrijfsruimte 1 = true ∧ alle.map (fun g => { b g with strijdMetDwingendRecht := true }.inroepbaar) = [false, false, false, false, true] ∧
    alle.map (fun g => { b g with grondkamerLegdeAndersOp := true }.inroepbaar) = [true, true, false, false, true] ∧ alle.map (fun g => { b g with grondkamerVernietigdeWijziging := true }.inroepbaar) = [true, true, false, false, true] ∧ alle.map (fun g => (b g).inroepbaar) = [true, true, true, true, true] := by decide

/-- Waarom de hypotheekhouder bij een woning het beding níét hoeft in te roepen (art. 3:264 lid 1, tweede zin): er zijn "gegronde redenen om aan te nemen dat". -/
@[artikel "3:264" 1]
inductive GeenInroeping where
  /-- a: de huur helpt de opbrengst. -/
  | huurInBelangVanOpbrengst
  /-- b: ook met de huur worden alle hypotheekhouders met het beding voldaan (zie `Executie.voldoendeMetHuur`). -/
  | voldoendeOpbrengst
  /-- c: bij de bekendmaking gebruikt niemand het goed als huurder. -/
  | geenHuurders
  deriving DecidableEq, Repr

/-- Moet de hypotheekhouder het beding vóór de verkoop inroepen? Als hij zo'n beding heeft, bij een openbare verkoop van een zaak die tot bewoning is bestemd (of een aandeel daarin of beperkt recht daarop), tenzij een van de gronden zich voordoet. -/
@[artikel "3:264" 1]
def art3_264_moetInroepen (uitdrukkelijkBeding openbareVerkoop totBewoningBestemd : Bool) (gegrondeRedenen : List GeenInroeping) : Bool := uitdrukkelijkBeding && openbareVerkoop && totBewoningBestemd && gegrondeRedenen.isEmpty

/-- **Veilt de bank een woning, dan moet zij eerst het huurbeding inroepen**, tenzij zij zo'n beding niet heeft of een van de drie redenen geldt. Bij een onderhandse verkoop en bij een winkel is er geen plicht. -/
theorem art3_264_plicht (r : GeenInroeping) (rs : List GeenInroeping) (a b : Bool) : art3_264_moetInroepen true true true [] = true ∧ art3_264_moetInroepen false a b [] = false ∧ art3_264_moetInroepen a false b [] = false ∧ art3_264_moetInroepen a b false [] = false ∧ art3_264_moetInroepen true true true (r :: rs) = false := by simp [art3_264_moetInroepen]

/-- Art. 3:264 lid 2: de drie jaar van art. 3:52 lopen vanaf de aanzegging of overneming. -/
@[artikel "3:264" 2]
def art3_264_laatsteDag (aanzegging : Dag) : Option Dag := (Vernietigingsgrond.andere (some aanzegging)).laatsteDag

/-- Art. 3:264 lid 2, slot: is de verhuur tegenover deze persoon vernietigd? Alleen "ten behoeve van degene die het inroept", en "niet verder dan met diens recht in overeenstemming is" (`metDiensRechtInOvereenstemming`). -/
@[artikel "3:264" 2]
def art3_264_vernietigdVoor (inroeper persoon : String) (metDiensRechtInOvereenstemming : Bool) : Bool := inroeper == persoon && metDiensRechtInOvereenstemming

/-- **Roept de bank het beding in, dan is de huur alleen voor haar vernietigd, niet voor de verhuurder.** Zij heeft daar drie jaar voor vanaf de aanzegging van de executie: aangezegd op 1 maart 2024, dan tot en met 1 maart 2027. -/
theorem art3_264_vernietigen (b : Bool) : art3_264_vernietigdVoor "bank" "bank" b = b ∧ art3_264_vernietigdVoor "bank" "verhuurder" b = false ∧ art3_264_laatsteDag (Datum.nr ⟨2024, 3, 1⟩) = some (Datum.nr ⟨2027, 3, 1⟩) := by
  refine ⟨by simp [art3_264_vernietigdVoor], by simp [art3_264_vernietigdVoor], by decide +kernel⟩

/-- Art. 3:264 lid 6: de laatste dag waarop de huurder nog is beschermd: de rechter stelt "een termijn … van ten hoogste zes maanden na de betekening" vast "waarbinnen geen ontruiming mag plaatsvinden". `bepaald`: de laatste dag van de termijn die hij vaststelde. -/
@[artikel "3:264" 6]
def art3_264_laatsteBeschermdeDag (betekend bepaald : Dag) : Dag := min bepaald (maandenLater betekend 6)

/-- Art. 3:264 lid 6: de eerste dag waarop mag worden ontruimd: de dag na die termijn. -/
@[artikel "3:264" 6]
def art3_264_eersteOntruimingsdag (betekend bepaald : Dag) : Dag := art3_264_laatsteBeschermdeDag betekend bepaald + 1

/-- **Na het verlof kan de huurder nog hoogstens zes maanden blijven**: betekend op 1 maart 2026, dan is 1 september de laatste beschermde dag en kan er op 2 september worden ontruimd. Een kortere termijn mag. -/
theorem art3_264_zesMaanden (b d : Dag) : let maart := Datum.nr ⟨2026, 3, 1⟩
    art3_264_laatsteBeschermdeDag b d ≤ maandenLater b 6 ∧ art3_264_eersteOntruimingsdag maart (Datum.nr ⟨2026, 12, 31⟩) = Datum.nr ⟨2026, 9, 2⟩ ∧ art3_264_laatsteBeschermdeDag maart (Datum.nr ⟨2026, 9, 1⟩) = Datum.nr ⟨2026, 9, 1⟩ ∧ art3_264_eersteOntruimingsdag maart (Datum.nr ⟨2026, 5, 1⟩) = Datum.nr ⟨2026, 5, 2⟩ :=
  ⟨Nat.min_le_right _ _, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 3:264 lid 8: ook de medehuurder van art. 7:266 of 7:267 is huurder. -/
@[artikel "3:264" 8]
def art3_264_huurder (huurder medehuurder : Bool) : Bool := huurder || medehuurder

/-- Art. 3:264 lid 8: tegen wie wordt het beding ingeroepen, als het gaat om wie in het gehuurde zit? -/
@[artikel "3:264" 8]
def art3_264_wederpartij (huurder medehuurder : Bool) : Bedingwederpartij := if art3_264_huurder huurder medehuurder then .huurderOfPachter else .ander

/-- **Ook de medehuurder hoeft zonder verlof van de rechter niet weg** (lid 5 en 8), en ook hij kan zich erop beroepen dat het huis al was verhuurd (lid 4). Met verlof werkt het beding tegen hem net als tegen de huurder. Tegen wie geen van beide is, geldt het niet. -/
theorem art3_264_lid8_medehuurder : let h (verlof alVerhuurd : Bool) : Huurbeding := { goed := .woonruimte, moetOntruimen := true, verlof, alVerhuurdBijVestiging := alVerhuurd }; let tegen (huurder medehuurder verlof alVerhuurd : Bool) := (h verlof alVerhuurd).inroepbaar .hypotheekhouder (art3_264_wederpartij huurder medehuurder)
    tegen false true false false = false ∧ tegen false true true false = true ∧ tegen false true true true = false ∧ tegen true false true false = true ∧ tegen true false false false = false ∧ tegen false false true false = false := by decide

/-- Art. 3:265: op een verbod om het goed te veranderen kan geen beroep worden gedaan als de kantonrechter de huurder, of de grondkamer de pachter of verpachter, machtigde. -/
@[artikel "3:265"]
def art3_265_veranderverbodGeldt (uitdrukkelijkInAkte gemachtigd : Bool) : Bool := uitdrukkelijkInAkte && !gemachtigd

/-- **Mag de huurder van de kantonrechter verbouwen, dan kan de bank zich niet op het verbouwverbod in de hypotheekakte beroepen.** Zonder machtiging wel, als het verbod er uitdrukkelijk in staat. -/
theorem art3_265_verbouwen (b : Bool) : art3_265_veranderverbodGeldt true b = !b ∧ art3_265_veranderverbodGeldt false b = false := by cases b <;> decide

/-- Hoe het met de oude toestand staat (art. 3:266). -/
@[artikel "3:266"]
inductive Herstelstand where
  | alHersteld
  /-- Hij brengt de zaak in de oude toestand terug, maar dat "is nog niet geschied". -/
  | volgtNog
  | geen
  deriving DecidableEq, Repr

/-- Art. 3:266, eerste zin: mag de hypotheekgever weghalen wat hij na de vestiging veranderde of toevoegde? Niet als het onderpand moest zijn; en alleen met herstel van de oude toestand. Zolang dat er nog niet is, moet hij zekerheid stellen als die wordt verlangd. -/
@[artikel "3:266"]
def art3_266_wegnemen (naVestigingAangebracht moestOnderpandZijn : Bool) (herstel : Herstelstand) (zekerheidVerlangd zekerheidGesteld : Bool) : Bool := naVestigingAangebracht && !moestOnderpandZijn && match herstel with
  | .alHersteld => true
  | .volgtNog => !zekerheidVerlangd || zekerheidGesteld
  | .geen => false

/-- **De keuken die de eigenaar zelf plaatste, mag hij weer meenemen**, als hij alles netjes achterlaat. De bank kan zekerheid vragen tot dat klaar is, daarna niet meer. -/
theorem art3_266_keuken (v g : Bool) : art3_266_wegnemen true false .alHersteld v g = true ∧ art3_266_wegnemen true false .volgtNog false g = true ∧ art3_266_wegnemen true false .volgtNog true g = g ∧ art3_266_wegnemen true false .geen v g = false ∧ art3_266_wegnemen true true .alHersteld v g = false ∧
    art3_266_wegnemen false false .alHersteld v g = false := by cases v <;> cases g <;> decide

/-- Wat er met te velde staande vruchten en beplantingen gebeurt (art. 3:266, tweede zin). -/
@[artikel "3:266"]
inductive Oogstrecht where
  /-- De gerechtigde mag ze oogsten. -/
  | oogsten
  /-- Oogsten kon niet voor de executie: hij en de koper gedragen zich tegenover elkaar als afgaande en opkomende pachters (art. 7:360). -/
  | alsAfgaandeEnOpkomendePachter
  | geen
  deriving DecidableEq, Repr

@[artikel "3:266"]
def art3_266_oogst (gerechtigd executieGeweest konDaarvoor : Bool) : Oogstrecht := if !gerechtigd then .geen else if !executieGeweest then .oogsten else if konDaarvoor then .geen else .alsAfgaandeEnOpkomendePachter

/-- **Staat het graan bij de veiling nog op het veld, dan moeten de oude gebruiker en de koper elkaar de ruimte geven om te oogsten**, zoals pachters die elkaar opvolgen. Kon hij al eerder oogsten, dan geeft deze zin hem na de executie niets. -/
theorem art3_266_graan (b : Bool) : art3_266_oogst true false b = .oogsten ∧ art3_266_oogst true true false = .alsAfgaandeEnOpkomendePachter ∧ art3_266_oogst true true true = .geen ∧ art3_266_oogst false b b = .geen := by cases b <;> decide

/-- Wat de hypotheekhouder zelf in handen wil nemen (art. 3:267 lid 1 en 2). -/
@[artikel "3:267" 1, artikel "3:267" 2]
inductive Inbezitname where
  /-- Lid 1: beheren, bij ernstig tekortschieten. -/
  | beheer (ernstigTekortgeschoten : Bool)
  /-- Lid 2: onder zich nemen, als dat voor de executie nodig is. -/
  | onderZichNemen (nodigVoorExecutie : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:267 lid 1, 2 en 5: alleen met een uitdrukkelijk beding én machtiging van de voorzieningenrechter. Wie die kan vragen (lid 6), staat bij `Hypotheekbeschikking.magIndienen`. -/
@[artikel "3:267" 1, artikel "3:267" 2, artikel "3:267" 5]
def Inbezitname.toegestaan (i : Inbezitname) (bedongen machtiging : Bool) : Bool := bedongen && machtiging && match i with
  | .beheer b | .onderZichNemen b => b

/-- **Zonder beding in de akte krijgt de bank het beheer niet, hoe groot de achterstand ook is.** Met een beding is ook de machtiging nodig, en de reden die bij die bevoegdheid hoort. -/
theorem art3_267_beding (i : Inbezitname) (m b : Bool) : i.toegestaan false m = false ∧ i.toegestaan b false = false ∧ (Inbezitname.beheer b).toegestaan true true = b ∧ (Inbezitname.onderZichNemen b).toegestaan true true = b := by cases b <;> simp [Inbezitname.toegestaan]

/-- Wie zich in de zaak bevindt (art. 3:267 lid 4). -/
@[artikel "3:267" 4]
structure AanwezigeInOnderpand where
  goed : Verhuurgoed
  huurder : Bool := false
  /-- Volgens art. 7:266 lid 1 of 7:267 lid 1. -/
  medehuurder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:267 lid 4: kan deze bevoegdheid, dus ook het beheer van lid 1, tegen hem worden ingeroepen? Tegen iedereen in de zaak, behalve de huurder van art. 3:264 lid 4 en 8: de huurder of medehuurder van woon- of bedrijfsruimte. -/
@[artikel "3:267" 4]
def Inbezitname.inroepbaarTegen (i : Inbezitname) (bedongen machtiging : Bool) (a : AanwezigeInOnderpand) : Bool := i.toegestaan bedongen machtiging && !(a.goed.woonOfBedrijfsruimte && art3_264_huurder a.huurder a.medehuurder)

/-- **Tegen een kraker kan de bank haar beheer inroepen, tegen de huurder van de woning of de winkel niet.** Ook de medehuurder is veilig, de pachter niet. Zonder machtiging kan het tegen niemand. -/
theorem art3_267_kraker (i : Inbezitname) (a : AanwezigeInOnderpand) : let mag (i : Inbezitname) (a : AanwezigeInOnderpand) := i.inroepbaarTegen true true a
    [Inbezitname.beheer true, .onderZichNemen true].all (fun i => mag i { goed := .woonruimte } && !mag i { goed := .woonruimte, huurder := true } && !mag i { goed := .bedrijfsruimte, huurder := true } && !mag i { goed := .woonruimte, medehuurder := true } && mag i { goed := .hoeve, huurder := true } && mag i { goed := .ander, huurder := true }) = true ∧
    mag (.beheer false) { goed := .woonruimte } = false ∧ i.inroepbaarTegen true false a = false ∧ i.inroepbaarTegen false true a = false := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;> simp [Inbezitname.inroepbaarTegen, Inbezitname.toegestaan]

/-- Wat vanaf de aanzegging moet worden geduld (art. 3:267a lid 1). -/
@[artikel "3:267a" 1]
inductive Duldplicht where
  /-- De gebruikelijke kennisgevingen van het te koop zijn aan de zaak. -/
  | kennisgeving
  /-- Belangstellenden laten bezichtigen. -/
  | bezichtiging
  deriving DecidableEq, Repr

/-- Art. 3:267a lid 1 en 2: moet hij dit op dag `op` dulden? De hypotheekgever altijd, een ander als hij een zaak gebruikt die tot bewoning is bestemd; vanaf de aanzegging van de executie. Leeskeuze: "een tot bewoning bestemde onroerende zaak" hoort alleen bij "eenieder die … gebruikt", dus de hypotheekgever moet het ook bij een winkel dulden. Andere lezing: "aan de zaak" slaat op die woning terug, en dan geldt het hele lid alleen voor woningen. -/
@[artikel "3:267a" 1, artikel "3:267a" 2]
def art3_267a_dulden (hypotheekgever gebruiktWoning : Bool) (aangezegd : Option Dag) (op : Dag) : Bool := (hypotheekgever || gebruiktWoning) && aangezegd.any (· ≤ op)

/-- Art. 3:267a lid 3: kan de hypotheekhouder dit bij weigering laten doorgaan met toepassing van art. 550 Rv? Het lid noemt alleen de bezichtiging. -/
@[artikel "3:267a" 3]
def Duldplicht.afdwingbaar (p : Duldplicht) (moetDulden geweigerd : Bool) : Bool := p == .bezichtiging && moetDulden && geweigerd

/-- **Ook de huurder van een woning moet kijkers binnenlaten zodra de veiling is aangezegd.** Weigert hij, dan kan de bank de bezichtiging afdwingen; voor het bord aan de gevel noemt lid 3 dat niet. -/
theorem art3_267a_kijkers (d : Dag) (g w : Bool) : art3_267a_dulden false true (some d) d = true ∧ art3_267a_dulden true false (some d) d = true ∧ art3_267a_dulden false false (some d) d = false ∧ art3_267a_dulden g w (some (d + 1)) d = false ∧ art3_267a_dulden g w none d = false ∧
    Duldplicht.bezichtiging.afdwingbaar g w = (g && w) ∧ Duldplicht.kennisgeving.afdwingbaar g w = false := by simp [art3_267a_dulden, Duldplicht.afdwingbaar, Nat.not_succ_le_self]

vereist WetboekVanBurgerlijkeRechtsvordering art "516" voor GeenInroeping omdat "art. 3:264 lid 1 onder c en lid 5: de bekendmaking van de executoriale verkoop"
vereist WetboekVanBurgerlijkeRechtsvordering art "544" voor art3_267a_dulden omdat "art. 3:264 lid 2 en 3:267a lid 2: de aanzegging van de executie"
vereist WetboekVanBurgerlijkeRechtsvordering art "550" voor Duldplicht.afdwingbaar omdat "art. 3:267a lid 3: gedwongen bezichtiging"

/-! ## Verkoop (art. 3:268) -/

/-- Hoe de hypotheekhouder zijn geld wil halen. -/
@[artikel "3:268" 1, artikel "3:268" 2, artikel "3:268" 4, artikel "3:268" 5]
inductive Hypotheekverhaal where
  /-- Lid 1: openbaar, bij een bevoegde notaris. -/
  | openbaar (bijNotaris : Bool)
  /-- Lid 2: onderhands, met goedkeuring van de voorzieningenrechter. -/
  | onderhands (goedgekeurd : Bool)
  /-- Lid 5: anders, zoals toe-eigening of een afspraak vooraf. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:268 lid 1, 2, 4 en 5: mag het? Bij verzuim, volgens de regels van het Wetboek van Burgerlijke Rechtsvordering. -/
@[artikel "3:268" 1, artikel "3:268" 2, artikel "3:268" 4, artikel "3:268" 5]
def Hypotheekverhaal.toegestaan (h : Hypotheekverhaal) (verzuim formaliteitenGevolgd : Bool) : Bool := verzuim && formaliteitenGevolgd && match h with
  | .openbaar b | .onderhands b => b
  | .anders => false

/-- Art. 3:268 lid 5, tweede zin: een beding dat ander verhaal mogelijk maakt, is nietig. -/
@[artikel "3:268" 5]
def Hypotheekverhaal.beding : Hypotheekverhaal → Geldigheid
  | .openbaar _ | .onderhands _ => .geldig
  | .anders => .nietig

/-- **Bij pand kunnen partijen na het verzuim zelf een andere verkoop afspreken, bij hypotheek komt er altijd een notaris of rechter aan te pas.** Een beding dat de bank het huis zonder hen mag houden of verkopen, is nietig. -/
theorem art3_268_tegenoverPand (v f b : Bool) : (Pandverkoop.afgesproken true true).toegestaan = true ∧ Hypotheekverhaal.anders.toegestaan v f = false ∧ Hypotheekverhaal.anders.beding = .nietig ∧ (Hypotheekverhaal.openbaar b).beding = .geldig ∧ (Hypotheekverhaal.onderhands b).beding = .geldig ∧
    (Hypotheekverhaal.openbaar b).toegestaan v f = (v && f && b) ∧ (Hypotheekverhaal.onderhands b).toegestaan v f = (v && f && b) := by simp [Pandverkoop.toegestaan, Hypotheekverhaal.toegestaan, Hypotheekverhaal.beding]

/-- Wie bij een onderhandse verkoop iets kan vragen of aanbieden (art. 3:268 lid 2). -/
@[artikel "3:268" 2]
inductive Verkoopbetrokkene where
  | hypotheekgever | hypotheekhouder
  /-- `executoriaal`: heeft hij executoriaal beslag gelegd, en niet alleen conservatoir? -/
  | beslaglegger (executoriaal : Bool)
  | beperktGerechtigde | ander
  deriving DecidableEq, Repr

/-- Art. 3:268 lid 2, eerste zin: kan hij de voorzieningenrechter om een onderhandse verkoop vragen? -/
@[artikel "3:268" 2]
def Verkoopbetrokkene.kanOnderhandsVragen : Verkoopbetrokkene → Bool
  | .hypotheekhouder | .hypotheekgever => true
  | .beslaglegger executoriaal => executoriaal
  | .beperktGerechtigde | .ander => false

/-- Een ander aanbod dat aan de rechter wordt voorgelegd (art. 3:268 lid 2, tweede zin). -/
@[artikel "3:268" 2]
structure Tegenaanbod where
  door : Verkoopbetrokkene
  /-- Hij heeft belang bij een hogere opbrengst van het goed. -/
  belangBijHogereOpbrengst : Bool := true
  /-- "voor de afloop van de behandeling van het verzoek". -/
  voorAfloopBehandeling : Bool := true
  /-- Een oordeel: niet alleen de prijs telt, ook bijvoorbeeld een voorbehoud. -/
  gunstiger : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:268 lid 2, tweede zin: kan de rechter bepalen dat de verkoop volgens dit aanbod geschiedt? Leeskeuze: het belang wordt alleen gevraagd van de hypotheekhouder, beslaglegger en beperkt gerechtigde, want de hypotheekgever staat vóór de komma met een eigen "door". Andere lezing: ook de hypotheekgever moet het hebben. -/
@[artikel "3:268" 2]
def Tegenaanbod.kanGevolgd (t : Tegenaanbod) : Bool := t.voorAfloopBehandeling && t.gunstiger && match t.door with
  | .hypotheekgever => true
  | .hypotheekhouder | .beslaglegger _ | .beperktGerechtigde => t.belangBijHogereOpbrengst
  | .ander => false

/-- **De eigenaar kan tot het einde van de zitting met een betere koper komen**, ook als die evenveel biedt maar zonder voorbehoud. Een vruchtgebruiker kan dat alleen als hij bij een hogere opbrengst belang heeft, een buurman nooit. Om de onderhandse verkoop zelf kan een vruchtgebruiker niet vragen, een beslaglegger alleen met executoriaal beslag. -/
theorem art3_268_beterBod (b : Bool) : let t (d : Verkoopbetrokkene) : Tegenaanbod := { door := d, belangBijHogereOpbrengst := b }; let alle : List Verkoopbetrokkene := [.hypotheekgever, .hypotheekhouder, .beslaglegger false, .beslaglegger true, .beperktGerechtigde, .ander]
    alle.map (fun d => (t d).kanGevolgd) = [true, b, b, b, b, false] ∧ { t .hypotheekgever with voorAfloopBehandeling := false }.kanGevolgd = false ∧ { t .hypotheekgever with gunstiger := false }.kanGevolgd = false ∧ alle.map (·.kanOnderhandsVragen) = [true, true, false, true, false, false] := by cases b <;> decide

/-- Art. 3:268 lid 2, slot: kan op dag `op` worden ontruimd? Vanaf het bepaalde tijdstip, en niet voor de inschrijving van de levering (art. 3:89). -/
@[artikel "3:268" 2]
def art3_268_ontruimen (bepaald : Dag) (ingeschreven : Option Dag) (op : Dag) : Bool := ingeschreven.any fun i => decide (max bepaald i ≤ op)

/-- **De oude eigenaar hoeft er niet uit voordat de levering is ingeschreven**, ook al is de dag die de rechter noemde voorbij. -/
theorem art3_268_eerstInschrijven (o : Dag) : art3_268_ontruimen 10 none o = false ∧ art3_268_ontruimen 10 (some 12) 11 = false ∧ art3_268_ontruimen 10 (some 12) 12 = true ∧ art3_268_ontruimen 10 (some 5) 9 = false ∧ art3_268_ontruimen 10 (some 5) 10 = true := ⟨rfl, by decide, by decide, by decide, by decide⟩

/-! ## De voorzieningenrechter (art. 3:264, 3:267, 3:268, 3:270 en 3:273) -/

/-- De beslissingen die deze afdeling aan de voorzieningenrechter geeft. -/
@[artikel "3:264" 6, artikel "3:267" 6, artikel "3:268" 3, artikel "3:270" 3, artikel "3:273" 2]
inductive Hypotheekbeschikking where
  /-- Art. 3:264 lid 5 en 6: verlof om het huurbeding in te roepen. -/
  | verlofHuurbeding
  /-- Art. 3:267 lid 1: machtiging tot beheer. -/
  | machtigingBeheer
  /-- Art. 3:267 lid 2: machtiging tot onder zich nemen. -/
  | machtigingOnderZichNemen
  /-- Art. 3:268 lid 2. -/
  | onderhandseVerkoop
  /-- Art. 3:270 lid 3: goedkeuring van de verklaring van de eerste hypotheekhouder. -/
  | goedkeuringVerklaring
  /-- Art. 3:273 lid 2: de verklaring dat hypotheken, beslagen en beperkte rechten zijn vervallen. -/
  | verklaringZuivering
  deriving DecidableEq, Repr

/-- Wie het verzoek indient. -/
@[artikel "3:267" 6, artikel "3:268" 3, artikel "3:270" 3, artikel "3:273" 2]
inductive Verzoekindiener where
  | advocaat | notaris | zelf
  deriving DecidableEq, Repr

/-- Art. 3:267 lid 6, 3:268 lid 3, 3:270 lid 3 en 3:273 lid 2: kan hij dit verzoek indienen? Een advocaat altijd, een notaris waar de wet hem noemt; bij het huurbeding doet art. 3:264 dat niet. Voor de onderhandse verkoop geldt ook een termijn (art. 548 Rv, `binnenTermijn`). -/
@[artikel "3:267" 6, artikel "3:268" 3, artikel "3:270" 3, artikel "3:273" 2]
def Hypotheekbeschikking.magIndienen (b : Hypotheekbeschikking) (door : Verzoekindiener) (binnenTermijn : Bool := true) : Bool :=
  (door == .advocaat || (door == .notaris && b != .verlofHuurbeding)) && (b != .onderhandseVerkoop || binnenTermijn)

/-- Is hogere voorziening uitgesloten? Bij de onderhandse verkoop tegen elke beschikking (art. 3:268 lid 3), bij het verlof, de goedkeuring en de verklaring alleen als die is gegeven. Over de machtiging van art. 3:267 zegt dit artikel niets. -/
@[artikel "3:264" 6, artikel "3:268" 3, artikel "3:270" 3, artikel "3:273" 2]
def Hypotheekbeschikking.geenHogereVoorziening (b : Hypotheekbeschikking) (toegewezen : Bool) : Bool := match b with
  | .onderhandseVerkoop => true
  | .verlofHuurbeding | .goedkeuringVerklaring | .verklaringZuivering => toegewezen
  | .machtigingBeheer | .machtigingOnderZichNemen => false

/-- Wie tot ontruiming kan worden veroordeeld. -/
@[artikel "3:264" 6, artikel "3:267" 3, artikel "3:268" 2]
inductive Ontruimer where
  /-- Art. 3:264 lid 6: de huurders (ook medehuurders, lid 8) en onderhuurders, voor zover "opgeroepen of verschenen". -/
  | huurderOfOnderhuurder (opgeroepen verschenen : Bool)
  /-- Art. 3:267 lid 3 en 3:268 lid 2: "de hypotheekgever en de zijnen". -/
  | hypotheekgeverOfDeZijnen
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:264 lid 6, 3:267 lid 3 en 3:268 lid 2: veroordeelt de rechter hem bij de toewijzing tot ontruiming? Bij het verlof en het onder zich nemen vanzelf, bij de onderhandse verkoop alleen als daarom is verzocht. Bij beheer niet. -/
@[artikel "3:264" 6, artikel "3:267" 3, artikel "3:268" 2]
def Hypotheekbeschikking.veroordeelt (b : Hypotheekbeschikking) (toegewezen verzocht : Bool) (wie : Ontruimer) : Bool := toegewezen && match b, wie with
  | .verlofHuurbeding, .huurderOfOnderhuurder opgeroepen verschenen => opgeroepen || verschenen
  | .machtigingOnderZichNemen, .hypotheekgeverOfDeZijnen => true
  | .onderhandseVerkoop, .hypotheekgeverOfDeZijnen => verzocht
  | _, _ => false

/-- **Bij een onderhandse verkoop moet de bank zelf om ontruiming vragen, bij het huurbeding hoort die er vanzelf bij.** Een onderhuurder die niet is opgeroepen en niet verscheen, wordt niet veroordeeld. Beheer geeft geen ontruiming, en de machtiging tot onder zich nemen treft alleen de hypotheekgever en de zijnen, niet de huurder. -/
theorem art3_264_ontruiming (v : Bool) : let huurder := Ontruimer.huurderOfOnderhuurder; let gever := Ontruimer.hypotheekgeverOfDeZijnen; let alle : List Hypotheekbeschikking := [.verlofHuurbeding, .machtigingBeheer, .machtigingOnderZichNemen, .onderhandseVerkoop, .goedkeuringVerklaring, .verklaringZuivering]
    alle.map (·.veroordeelt true v gever) = [false, false, true, v, false, false] ∧ alle.map (·.veroordeelt true v (huurder true false)) = [true, false, false, false, false, false] ∧ Hypotheekbeschikking.verlofHuurbeding.veroordeelt true v (huurder false true) = true ∧ Hypotheekbeschikking.verlofHuurbeding.veroordeelt true v (huurder false false) = false ∧
    alle.all (fun b => !b.veroordeelt false v gever && !b.veroordeelt false v (huurder true true) && !b.veroordeelt true v .ander) = true := by cases v <;> decide

/-- **Alleen voor het huurbeding is altijd een advocaat nodig**; de andere verzoeken kan ook de notaris doen, niet de partij zelf. Wordt het verlof of de goedkeuring geweigerd, dan sluit de wet hoger beroep niet uit; bij de onderhandse verkoop wel. -/
theorem art3_268_procedure : let alle : List Hypotheekbeschikking := [.verlofHuurbeding, .machtigingBeheer, .machtigingOnderZichNemen, .onderhandseVerkoop, .goedkeuringVerklaring, .verklaringZuivering]
    alle.map (·.magIndienen .notaris) = [false, true, true, true, true, true] ∧ alle.all (·.magIndienen .advocaat) = true ∧ alle.any (·.magIndienen .zelf) = false ∧ alle.map (·.magIndienen .advocaat false) = [true, true, true, false, true, true] ∧
    alle.map (·.geenHogereVoorziening true) = [true, false, false, true, true, true] ∧ alle.map (·.geenHogereVoorziening false) = [false, false, false, true, false, false] := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "548" voor Hypotheekbeschikking.magIndienen omdat "art. 3:268 lid 3: de termijn voor het verzoek tot onderhandse verkoop"

/-! ## De opbrengst (art. 3:264 lid 6 en 7, 3:270–3:272) -/

/-- Een recht dat door de executie verloren gaat en waarvoor de gerechtigde een vergoeding krijgt: van een huurder of pachter na vernietiging (art. 3:264 lid 7), of een ander beperkt recht (art. 3:282). -/
@[artikel "3:264" 7, artikel "3:282" 1]
structure VervallenRecht where
  /-- De schade, of de waarde van het vervallen recht. -/
  schade : Nat
  /-- De nummers van de hypotheken tegen wier houders hij zijn recht niet kon inroepen. Bij een huurder: wie het huurbeding tegen hem kan inroepen (`Huurbeding.inroepbaar`). -/
  nietTegen : List Nat
  /-- Hij kon zijn recht ook niet tegen de beslagleggers inroepen (art. 3:282). -/
  ookNietTegenBeslag : Bool := false
  deriving DecidableEq, Repr

/-- De executie van een verhypothekeerd goed. -/
@[artikel "3:270" 1, artikel "3:270" 2, artikel "3:264" 7]
structure Executie where
  koopprijs : Nat
  kosten : Nat
  /-- De hypotheken, van de hoogste naar de laagste rang (zie `Hypotheekrecht.gaatVoor`). -/
  hypotheken : List Hypotheekrecht
  vervallenRechten : List VervallenRecht := []
  /-- Wie op het goed of de koopprijs beslag legde, zonder hypotheek of voorrang. -/
  beslagleggers : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 1, tweede zin: "De kosten van de executie worden uit de koopprijs voldaan." -/
@[artikel "3:270" 1]
def Executie.netto (e : Executie) : Nat := e.koopprijs - e.kosten

/-- De vergoedingen die meteen na hypotheek `h` komen, met `lager` de hypotheken van een lagere rang: het recht kon niet tegen `h` worden ingeroepen, en wel tegen elke lagere. -/
@[artikel "3:264" 7, artikel "3:282" 1]
def vergoedingenNa (vs : List VervallenRecht) (h : Hypotheekrecht) (lager : List Hypotheekrecht) : List VervallenRecht := vs.filter fun v => v.nietTegen.contains h.nummer && !lager.any (v.nietTegen.contains ·.nummer)

/-- De hypotheken van hoog naar laag, na elke hypotheek met de vergoedingen die daar "onmiddellijk na" komen (art. 3:264 lid 7 en 3:282): bij de laatste van de hypotheken waartegen dat recht niet kon worden ingeroepen. Hypotheken met een lagere rang waartegen het wel kon, komen dus na de vergoeding. -/
@[artikel "3:264" 7, artikel "3:282" 1]
def metVergoedingen (vs : List VervallenRecht) : List Hypotheekrecht → List (List Nat)
  | [] => []
  | h :: lager => [h.gedekt] :: (vergoedingenNa vs h lager).map (·.schade) :: metVergoedingen vs lager

/-- De groepen in volgorde: per hypotheek twee, de hypotheek zelf en de vergoedingen meteen erna; dan de beslagleggers, en de vergoedingen die na hen komen. Leeskeuze: vergoedingen op dezelfde plaats delen naar evenredigheid, omdat de wet onder hen geen voorrang geeft. -/
@[artikel "3:264" 7, artikel "3:270" 1]
def Executie.groepen (e : Executie) : List (List Nat) :=
  metVergoedingen (e.vervallenRechten.filter (!·.ookNietTegenBeslag)) e.hypotheken ++ [e.beslagleggers, (e.vervallenRechten.filter (·.ookNietTegenBeslag)).map (·.schade)]

/-- Art. 3:270 lid 1 en 2: wat ieder volgens de wet krijgt, en het overschot voor de eigenaar. Worden allen het eens (lid 5), dan geldt hun eigen verdeling. -/
@[artikel "3:270" 1, artikel "3:270" 2, artikel "3:264" 7]
def Executie.verdeling (e : Executie) : List (List Nat) × Nat :=
  let uit := verdeelOpbrengst e.netto e.groepen
  (uit, e.netto - (uit.map List.sum).sum)

/-- Per hypotheek, van hoog naar laag, wat haar houder uit de opbrengst krijgt. -/
@[artikel "3:270" 2]
def Executie.perHypotheek (e : Executie) : List (Hypotheekrecht × Nat) := e.hypotheken.zip ((e.verdeling.1.zipIdx.filter (·.2 % 2 == 0)).map (·.1.sum))

/-- **Wat er is uitgekeerd en wat de eigenaar krijgt, is samen precies de netto-opbrengst.** Er blijft niets hangen. -/
theorem art3_270_sluit (e : Executie) : (e.verdeling.1.map List.sum).sum + e.verdeling.2 = e.netto := by
  have := art3_277_nietMeer e.netto e.groepen
  simp only [Executie.verdeling]; omega

/-- Een hypotheek voor de voorbeelden hierna, met een vast bedrag en zonder rente. -/
def voorbeeldhypotheek (nummer : Nat) (houder : String) (bedrag : Nat) : Hypotheekrecht := { nummer, houder, inschrijving := { tijdstip := nummer, akteDag := nummer }, hoofdsom := bedrag, bedrag := .vast bedrag }

/-- Een huis van 300.000 met 10.000 kosten. De eerste bank heeft 250.000 te vorderen, de tweede 60.000 met een maximum van 50.000: de tweede krijgt 40.000 en de eigenaar niets. Brengt het 320.000 op, dan houdt hij 10.000 over. -/
theorem art3_270_voorbeeld : let e : Executie := { koopprijs := 300000, kosten := 10000, hypotheken := [voorbeeldhypotheek 1 "eerste" 250000, { voorbeeldhypotheek 2 "tweede" 60000 with bedrag := .hoogstens 50000 }] }
    e.verdeling = ([[250000], [], [40000], [], [], []], 0) ∧ { e with koopprijs := 320000 }.verdeling = ([[250000], [], [50000], [], [], []], 10000) ∧ ({ e with koopprijs := 320000 } : Executie).perHypotheek.map (·.2) = [250000, 50000] := by decide

/-- **De huurder die moet vertrekken, komt meteen na de bank die hem wegstuurde**, dus nog voor een lagere bank zonder huurbeding (art. 3:264 lid 7). Van 250 krijgt de eerste bank 200 en de huurder zijn schade van 50; de tweede, die het beding niet had, niets. Kon ook de tweede het beding inroepen, dan krijgt de huurder niets. Had alleen de tweede het,
dan komt hij na haar. -/
theorem art3_264_lid7_plaats : let e (nietTegen : List Nat) : Executie := { koopprijs := 260, kosten := 10, hypotheken := [voorbeeldhypotheek 1 "A" 200, voorbeeldhypotheek 2 "B" 100], vervallenRechten := [{ schade := 50, nietTegen }], beslagleggers := [40] }
    (e [1]).verdeling = ([[200], [50], [0], [], [0], []], 0) ∧ (e [1, 2]).verdeling = ([[200], [], [50], [0], [0], []], 0) ∧ (e [2]).verdeling = ([[200], [], [50], [0], [0], []], 0) ∧ ({ e [1, 2] with koopprijs := 370 } : Executie).verdeling = ([[200], [], [100], [50], [10], []], 0) ∧ ({ e [1] with koopprijs := 330 } : Executie).verdeling = ([[200], [50], [70], [], [0], []], 0) := by decide

/-- **Een vruchtgebruik tussen twee hypotheken in wordt na de eerste vergoed** (art. 3:282), tenzij het ook niet tegen een beslag kon worden ingeroepen; dan pas na de beslagleggers. Dezelfde regel als `art3_282_vergoeding`. -/
theorem art3_282_tussenHypotheken : let e (b : Bool) : Executie := { koopprijs := 300, kosten := 0, hypotheken := [voorbeeldhypotheek 1 "A" 200, voorbeeldhypotheek 2 "B" 60], vervallenRechten := [{ schade := 70, nietTegen := [1], ookNietTegenBeslag := b }], beslagleggers := [10] }
    (e false).verdeling = ([[200], [70], [30], [], [0], []], 0) ∧ art3_282_vergoeding (.beperktRecht .vruchtgebruik 70) (some .hypotheekhouder) 300 200 = 70 ∧ (e true).verdeling = ([[200], [], [60], [], [10], [30]], 0) ∧ art3_282_vergoeding (.beperktRecht .vruchtgebruik 70) (some .beslaglegger) 300 270 = 30 := by decide

/-- Art. 3:264 lid 1 onder b en lid 6: worden alle hypotheekhouders `metBeding` (die het beding maakten en het tegen de huurder kunnen inroepen) ook voldaan als de huur blijft? `e` is de te verwachten executie met de huur in stand. Hogere hypotheken zonder beding gaan daarbij gewoon voor. -/
@[artikel "3:264" 1, artikel "3:264" 6]
def Executie.voldoendeMetHuur (e : Executie) (metBeding : List Nat) : Bool := (e.perHypotheek.filter fun p => metBeding.contains p.1.nummer).all fun p => decide (p.1.gedekt ≤ p.2)

/-- Art. 3:264 lid 6: verleent de voorzieningenrechter het verlof? Ja, tenzij ook met de huur "kennelijk" genoeg zal worden verkregen. -/
@[artikel "3:264" 6]
def Executie.verlofVerleend (e : Executie) (metBeding : List Nat) : Bool := !e.voldoendeMetHuur metBeding

/-- **De bewoner mag blijven als de bank ook met hem erin haar geld krijgt, maar een hogere hypotheek zonder huurbeding telt daarbij mee.** De eerste bank heeft 200 te vorderen, de tweede, met huurbeding, 100. Brengt het verhuurde huis 299 op, dan komt de tweede tekort en volgt verlof; bij 300 niet. Had alleen de eerste het beding, dan is 200 genoeg. -/
theorem art3_264_verlofEnRang : let e (n : Nat) : Executie := { koopprijs := n, kosten := 0, hypotheken := [voorbeeldhypotheek 1 "A" 200, voorbeeldhypotheek 2 "B" 100] }; let h (v : Bool) : Huurbeding := { goed := .woonruimte, moetOntruimen := true, verlof := v }
    (e 250).verlofVerleend [2] = true ∧ (e 299).verlofVerleend [2] = true ∧ (e 300).verlofVerleend [2] = false ∧ (e 200).verlofVerleend [1] = false ∧ (e 199).verlofVerleend [1] = true ∧ (e 250).verlofVerleend [1, 2] = true ∧ (h ((e 299).verlofVerleend [2])).inroepbaar = true ∧ (h ((e 300).verlofVerleend [2])).inroepbaar = false := by decide

/-- Art. 3:264 lid 7, tweede zin: wat er wordt gereserveerd zolang niet vaststaat dat de koper het beding niet gebruikt: de te verwachten schade, uit wat aan "de schuldeisers met een lagere rang" dan de huurder toekomt. `v` staat niet in `e`. Over het overschot van de eigenaar zegt de zin niets. -/
@[artikel "3:264" 7]
def Executie.reservering (e : Executie) (v : VervallenRecht) (koper : Bedinginroeper) (staatVastDatKoperAfziet : Bool) : Nat :=
  let plaats := (e.hypotheken.zipIdx.filter fun p => v.nietTegen.contains p.1.nummer).foldl (fun n p => max n (p.2 + 1)) 0
  if koper.mag && !staatVastDatKoperAfziet && decide (0 < plaats) then min v.schade ((e.verdeling.1.drop (2 * plaats)).map List.sum).sum else 0

/-- **Kan de koper de huurder nog wegsturen, dan houdt de notaris diens schade in op wat de lagere schuldeisers krijgen**, en niet meer dan dat. Ziet de koper ervan af, of mag hij het niet, dan krijgen zij alles. -/
theorem art3_264_reserveren (b : Bool) : let e : Executie := { koopprijs := 300, kosten := 0, hypotheken := [voorbeeldhypotheek 1 "A" 200, voorbeeldhypotheek 2 "B" 60], beslagleggers := [30] }; let v (s : Nat) (n : List Nat) : VervallenRecht := { schade := s, nietTegen := n }; let koper := Bedinginroeper.koper true true true
    e.reservering (v 50 [1]) koper false = 50 ∧ e.reservering (v 95 [1]) koper false = 90 ∧ e.reservering (v 50 [1, 2]) koper false = 30 ∧ e.reservering (v 50 [2]) koper false = 30 ∧ e.reservering (v 50 [1]) koper true = 0 ∧ e.reservering (v 50 [1]) (.koper true true false) b = 0 ∧ e.reservering (v 50 []) koper b = 0 := by cases b <;> decide

/-- Zijn er naast de verkoper anderen die meedelen (art. 3:270 lid 2 en 3)? Een hypotheek van een ander, een beslag, of een huurder, pachter of beperkt gerechtigde wiens recht verloren gaat. -/
@[artikel "3:270" 2, artikel "3:270" 3]
def Executie.anderen (e : Executie) (verkoper : String) : Bool := e.hypotheken.any (·.houder != verkoper) || !e.beslagleggers.isEmpty || !e.vervallenRechten.isEmpty

/-- De verklaring waarmee de eerste hypotheekhouder zijn deel meteen kan krijgen (art. 3:270 lid 3). -/
@[artikel "3:270" 3]
structure EersteVerklaring where
  overgelegdOp : Dag
  /-- "met vermelding van schuldeisers wier vordering boven de zijne rang neemt". -/
  vermeldtHogereSchuldeisers : Bool := true
  /-- Met een aantekening van de voorzieningenrechter dat hij haar heeft goedgekeurd. -/
  goedgekeurd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 3: telt de verklaring? De verkoper is de eerste hypotheekhouder, en de verklaring lag er "vóór of op de betaaldag". -/
@[artikel "3:270" 3]
def EersteVerklaring.telt (v : EersteVerklaring) (e : Executie) (verkoper : String) (betaaldag : Dag) : Bool := e.hypotheken.head?.any (·.houder == verkoper) && decide (v.overgelegdOp ≤ betaaldag) && v.vermeldtHogereSchuldeisers && v.goedgekeurd

/-- Wat de notaris met de netto-opbrengst doet (art. 3:270 lid 2, 3 en 5). -/
@[artikel "3:270" 2, artikel "3:270" 3, artikel "3:270" 5]
inductive Notarishandeling where
  /-- Lid 2: de verkoper zijn deel volgens diens verklaring, het overschot aan de eigenaar. -/
  | uitkerenAanVerkoperEnEigenaar
  /-- Lid 3: aan de verkoper uitkeren wat hem volgens zijn goedgekeurde verklaring toekomt, de rest storten. -/
  | eersteUitkerenRestStorten
  /-- Lid 3: alles onverwijld storten bij een bewaarder. -/
  | storten
  /-- Lid 5: aan ieder uitkeren wat zij onderling zijn overeengekomen. -/
  | uitkerenVolgensAfspraak
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 2, 3 en 5. Bij lid 2 is verondersteld dat de verkoper de notaris de verklaring geeft waaruit blijkt wat hem toekomt; zolang zij er niet is, kan de notaris hem niets afdragen. `verklaring` is die van lid 3. `eensOp`: de dag waarop alle hypotheekhouders, beslagleggers, gerechtigden wier recht vervalt en de eigenaar het over de verdeling eens werden; dat telt alleen "vóór de betaaldag". -/
@[artikel "3:270" 2, artikel "3:270" 3, artikel "3:270" 5]
def Executie.notarisMoet (e : Executie) (verkoper : String) (betaaldag : Dag) (eensOp : Option Dag) (verklaring : Option EersteVerklaring) : Notarishandeling :=
  if !e.anderen verkoper then .uitkerenAanVerkoperEnEigenaar
  else if eensOp.any (· < betaaldag) then .uitkerenVolgensAfspraak
  else if verklaring.any (·.telt e verkoper betaaldag) then .eersteUitkerenRestStorten else .storten

/-- Art. 3:270 lid 4: mag de notaris de uitkering aan de hypotheekhouder opschorten tot de voorzieningenrechter heeft beslist? Hij "kan" dat als hij ernstige redenen heeft om te vermoeden dat de verklaring van lid 2 of 3 onjuist is. Het gaat alleen om die uitkering: wat hij moet storten, stort hij. -/
@[artikel "3:270" 4]
def Notarishandeling.magOpschorten (n : Notarishandeling) (ernstigeRedenenVoorVermoeden : Bool) : Bool := ernstigeRedenenVoorVermoeden && (n == .uitkerenAanVerkoperEnEigenaar || n == .eersteUitkerenRestStorten)

/-- Hoeveel hypotheken van de verkoper "in rang onmiddellijk bij de eerste aansluiten", de eerste meegeteld. Het houdt op bij een hypotheek van een ander, en ook als daartussen een huurder, pachter of beperkt gerechtigde een vergoeding krijgt. -/
@[artikel "3:270" 3]
def aansluitendeHypotheken (verkoper : String) (vs : List VervallenRecht) : List Hypotheekrecht → Nat
  | [] => 0
  | h :: lager => if h.houder != verkoper then 0 else if (vergoedingenNa vs h lager).isEmpty then 1 + aansluitendeHypotheken verkoper vs lager else 1

/-- Wat de notaris rechtstreeks aan de verkoper uitkeert en wat hij stort. Bij lid 3 hoort daar ook bij wat hem toekomt voor hypotheken "die … in rang onmiddellijk bij de eerste aansluiten". Leeskeuze: het bedrag is wat de verkoper volgens de wettelijke verdeling krijgt, dus de verklaring is juist. -/
@[artikel "3:270" 2, artikel "3:270" 3]
def Executie.uitTeKerenEnTeStorten (e : Executie) (verkoper : String) (n : Notarishandeling) : Nat × Nat := match n with
  | .uitkerenAanVerkoperEnEigenaar => ((e.perHypotheek.map (·.2)).sum, 0)
  | .eersteUitkerenRestStorten => let zijn := ((e.perHypotheek.take (aansluitendeHypotheken verkoper (e.vervallenRechten.filter (!·.ookNietTegenBeslag)) e.hypotheken)).map (·.2)).sum; (zijn, e.netto - zijn)
  | .storten => (0, e.netto)
  | .uitkerenVolgensAfspraak => (0, 0)

/-- **Een tweede hypotheekhouder die dwarsligt, houdt het geld van de eerste bank niet tegen**, als haar verklaring op de betaaldag er is en is goedgekeurd: zij krijgt haar 200, ook voor een aansluitende tweede hypotheek, en de rest gaat naar de bewaarder. Komt de verklaring een dag later, of verkoopt de tweede, dan wordt alles gestort. Eens worden kan
tot de dag vóór de betaaldag. -/
theorem art3_270_dwarsligger : let e : Executie := { koopprijs := 300, kosten := 10, hypotheken := [voorbeeldhypotheek 1 "A" 150, voorbeeldhypotheek 2 "A" 50, voorbeeldhypotheek 3 "B" 60, voorbeeldhypotheek 4 "A" 5] }; let v : EersteVerklaring := { overgelegdOp := 20 }; let doet := fun v => e.notarisMoet "A" 20 none (some v)
    doet v = .eersteUitkerenRestStorten ∧ e.uitTeKerenEnTeStorten "A" (doet v) = (200, 90) ∧ doet { v with overgelegdOp := 21 } = .storten ∧ doet { v with goedgekeurd := false } = .storten ∧ doet { v with vermeldtHogereSchuldeisers := false } = .storten ∧ e.notarisMoet "B" 20 none (some v) = .storten ∧ e.notarisMoet "A" 20 none none = .storten ∧
    e.uitTeKerenEnTeStorten "A" .storten = (0, 290) ∧ e.notarisMoet "A" 20 (some 19) (some v) = .uitkerenVolgensAfspraak ∧ e.notarisMoet "A" 20 (some 20) none = .storten ∧ e.uitTeKerenEnTeStorten "A" .uitkerenVolgensAfspraak = (0, 0) := by decide

/-- **Staat de weggestuurde huurder tussen twee hypotheken van dezelfde bank, dan krijgt zij van de notaris alleen haar eerste hypotheek uitbetaald**; de rest gaat naar de bewaarder. Komt de huurder pas na de tweede hypotheek, of een vergoeding pas na de beslagleggers, dan sluiten de twee wel op elkaar aan. -/
theorem art3_270_lid3_ertussen : let e (n : List Nat) (b : Bool) : Executie := { koopprijs := 300, kosten := 10, hypotheken := [voorbeeldhypotheek 1 "A" 150, voorbeeldhypotheek 2 "A" 50], vervallenRechten := [{ schade := 30, nietTegen := n, ookNietTegenBeslag := b }] }; let stort (e : Executie) := e.uitTeKerenEnTeStorten "A" (e.notarisMoet "A" 20 none (some { overgelegdOp := 20 }))
    (e [1] false).verdeling.1 = [[150], [30], [50], [], [], []] ∧ stort (e [1] false) = (150, 140) ∧ stort (e [1, 2] false) = (200, 90) ∧ stort (e [2] false) = (200, 90) ∧ stort (e [1] true) = (200, 90) := by decide

/-- **Zonder hypotheek is er geen eerste hypotheekhouder**: een verklaring van lid 3 telt dan nooit. -/
theorem art3_270_lid3_geenHypotheek (e : Executie) (h : e.hypotheken = []) (v : EersteVerklaring) (wie : String) (d : Dag) : v.telt e wie d = false := by simp [EersteVerklaring.telt, h]

/-- **Is de bank de enige, dan krijgt zij haar deel en de eigenaar de rest, zonder omweg.** Eén beslag, een vervallen recht of een hypotheek van een ander maakt dat anders. -/
theorem art3_270_enige : let e : Executie := { koopprijs := 300, kosten := 10, hypotheken := [voorbeeldhypotheek 1 "A" 150, voorbeeldhypotheek 2 "A" 50] }; let doet := fun (e : Executie) => e.notarisMoet "A" 20 none none
    doet e = .uitkerenAanVerkoperEnEigenaar ∧ e.uitTeKerenEnTeStorten "A" (doet e) = (200, 0) ∧ e.verdeling.2 = 90 ∧ doet { e with beslagleggers := [1] } = .storten ∧ doet { e with vervallenRechten := [{ schade := 1, nietTegen := [1] }] } = .storten ∧ doet { e with hypotheken := [voorbeeldhypotheek 1 "A" 150, voorbeeldhypotheek 2 "B" 50] } = .storten := by decide

/-- **Vertrouwt de notaris de verklaring niet, dan mag hij de uitkering aan de bank ophouden, maar niet het storten.** Zonder ernstige redenen mag het niet. -/
theorem art3_270_opschorten (b : Bool) : [Notarishandeling.uitkerenAanVerkoperEnEigenaar, .eersteUitkerenRestStorten, .storten, .uitkerenVolgensAfspraak].map (·.magOpschorten b) = [b, b, false, false] := by cases b <;> decide

/-- Wie naast de notaris voor een fout met het geld kan worden aangesproken (art. 3:270 lid 6). -/
@[artikel "3:270" 6]
inductive Aansprakelijke270 where
  | notaris | staat
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 6: ieder voor het geheel, "voor zover de verplichtingen welke ingevolge dit artikel op de notaris rusten, niet worden nagekomen". `schade`: wat daaruit voor de belanghebbende voortvloeit. -/
@[artikel "3:270" 6]
def art3_270_aansprakelijk (plichtUitDitArtikelGeschonden : Bool) (schade : Nat) : List (Aansprakelijke270 × Nat) := if plichtUitDitArtikelGeschonden then [(.notaris, schade), (.staat, schade)] else []

/-- Art. 3:270 lid 7: geldt deze bepaling in de verkoopvoorwaarden? Niet als zij van dit artikel afwijkt. -/
@[artikel "3:270" 7]
def art3_270_voorwaardeGeldt (wijktAfVanDitArtikel : Bool) : Bool := !wijktAfVanDitArtikel

/-- **Maakt de notaris het geld te vroeg over, dan kan de benadeelde ook de Staat voor alles aanspreken**, en de veilingvoorwaarden kunnen dat niet anders regelen. Voor een andere fout van de notaris geldt dit lid niet. -/
theorem art3_270_staat (n : Nat) : art3_270_aansprakelijk true n = [(.notaris, n), (.staat, n)] ∧ art3_270_aansprakelijk false n = [] ∧ art3_270_voorwaardeGeldt true = false ∧ art3_270_voorwaardeGeldt false = true := ⟨rfl, rfl, rfl, rfl⟩

vereist WetboekVanBurgerlijkeRechtsvordering art "445" voor Notarishandeling omdat "art. 3:270 lid 3: de eisen aan de bewaarder"
vereist WetboekVanBurgerlijkeRechtsvordering art "551" voor Executie omdat "art. 3:271 lid 1: de gerechtelijke rangregeling"

/-- Wie bij de opbrengst betrokken is (art. 3:270 lid 5, 3:271 en 3:272). -/
@[artikel "3:270" 5, artikel "3:271" 1, artikel "3:272" 1, artikel "3:272" 2]
inductive Opbrengstbetrokkene where
  | hypotheekhouder
  /-- Een schuldeiser die op het goed of de koopprijs beslag legde, of zijn vordering aan art. 3:264 lid 7 ontleent. -/
  | schuldeiser
  /-- Een beperkt gerechtigde wiens recht door de executie vervalt. -/
  | beperktGerechtigde
  /-- "degene wiens goed is verkocht". -/
  | eigenaar
  /-- De schuldenaar, als hij geen eigenaar is. -/
  | schuldenaar
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:271 lid 1: kan hij een gerechtelijke rangregeling vragen? Na de betaling van de koopprijs, en alleen de belanghebbenden van art. 3:270 lid 5. -/
@[artikel "3:271" 1]
def Opbrengstbetrokkene.kanRangregelingVragen (o : Opbrengstbetrokkene) (koopprijsBetaald : Bool) : Bool := koopprijsBetaald && (o == .hypotheekhouder || o == .schuldeiser || o == .beperktGerechtigde || o == .eigenaar)

/-- Art. 3:271: worden zij het niet eens, dan keert de bewaarder uit volgens de gesloten rangregeling. Komen zij er alsnog uit, dan op vertoon van een authentieke akte (lid 2). -/
@[artikel "3:271" 1, artikel "3:271" 2]
def art3_271_bewaarderKeertUit (rangregelingGesloten overeenstemming blijktUitAuthentiekeAkte : Bool) : Bool := rangregelingGesloten || (overeenstemming && blijktUitAuthentiekeAkte)

/-- **Ook de eigenaar kan na de betaling om een verdeling door de rechter vragen, een schuldenaar die geen eigenaar is niet.** Een onderhands briefje dat zij het eens zijn, is voor de bewaarder niet genoeg. -/
theorem art3_271_rangregeling (a b : Bool) : [Opbrengstbetrokkene.hypotheekhouder, .schuldeiser, .beperktGerechtigde, .eigenaar, .schuldenaar, .ander].map (·.kanRangregelingVragen a) = [a, a, a, a, false, false] ∧ art3_271_bewaarderKeertUit true a b = true ∧ art3_271_bewaarderKeertUit false a b = (a && b) := by cases a <;> cases b <;> decide

/-- Art. 3:272 lid 1: de laatste dag waarop de verkoper die van de notaris betaling ontving, rekening en verantwoording moet doen. Alleen "desverlangd", en alleen aan de eigenaar en de schuldenaar. `none`: hij hoeft het tegenover deze persoon niet. -/
@[artikel "3:272" 1]
def art3_272_lid1_laatsteDag (betalingOntvangen : Option Dag) (verlangd : Bool) (tegenover : Opbrengstbetrokkene) : Option Dag :=
  if verlangd && (tegenover == .eigenaar || tegenover == .schuldenaar) then betalingOntvangen.bind fun d => AlgemeneTermijnenwet.einddag d (.maanden 1) else none

/-- Art. 3:272 lid 2: de laatste dag waarop deze persoon die rekening en verantwoording kan vragen: een maand na de sluiting van de rangregeling waarin hij is begrepen, "indien hij daarbij een rechtstreeks belang heeft". `none`: hij kan het niet. -/
@[artikel "3:272" 2]
def art3_272_lid2_laatsteDag (o : Opbrengstbetrokkene) (begrepenInRangregeling rechtstreeksBelang : Bool) (sluiting : Dag) : Option Dag :=
  if (o == .hypotheekhouder || o == .schuldeiser || o == .beperktGerechtigde) && begrepenInRangregeling && rechtstreeksBelang then AlgemeneTermijnenwet.einddag sluiting (.maanden 1) else none

/-- **De eigenaar kan van de bank een afrekening eisen, binnen een maand na de betaling.** Betaald of gesloten op 3 maart 2025, dan is dat 3 april. Een andere schuldeiser kan het alleen vragen als hij in de rangregeling zat en er rechtstreeks belang bij heeft. -/
theorem art3_272_afrekening (b : Bool) (d : Dag) : let maart := Datum.nr ⟨2025, 3, 3⟩; let april := some (Datum.nr ⟨2025, 4, 3⟩); let alle := [Opbrengstbetrokkene.hypotheekhouder, .schuldeiser, .beperktGerechtigde, .eigenaar, .schuldenaar, .ander]
    alle.map (art3_272_lid1_laatsteDag (some maart) true) = [none, none, none, april, april, none] ∧ art3_272_lid1_laatsteDag (some d) false .eigenaar = none ∧ art3_272_lid1_laatsteDag none b .eigenaar = none ∧
    alle.map (art3_272_lid2_laatsteDag · true true maart) = [april, april, april, none, none, none] ∧ art3_272_lid2_laatsteDag .schuldeiser b false d = none ∧ art3_272_lid2_laatsteDag .schuldeiser false b d = none := by
  refine ⟨by decide +kernel, rfl, by cases b <;> rfl, by decide +kernel, by cases b <;> rfl, by cases b <;> rfl⟩

/-! ## Wat er met de rechten op het goed gebeurt (art. 3:270 lid 1 en 3:273) -/

/-- Aan wie de koper betaalt (art. 3:270 lid 1). -/
@[artikel "3:270" 1]
inductive Koopprijsontvanger where
  /-- De notaris te wiens overstaan de openbare verkoop plaatsvond. -/
  | veilingnotaris
  /-- De notaris die na een onderhandse verkoop de akte van overdracht verleed. -/
  | aktenotaris
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:270 lid 1: is de koopprijs voldaan? Alleen "in handen van de notaris", de veilingnotaris bij openbare en de aktenotaris bij onderhandse verkoop, en helemaal. -/
@[artikel "3:270" 1]
def Executie.koopprijsVoldaan (e : Executie) (openbaar : Bool) (aan : Koopprijsontvanger) (betaald : Nat) : Bool := aan == (if openbaar then .veilingnotaris else .aktenotaris) && decide (e.koopprijs ≤ betaald)

/-- Een recht op het verkochte goed (art. 3:273 lid 1). -/
@[artikel "3:273" 1]
inductive RechtOpVerkocht where
  | hypotheek
  /-- Een ingeschreven beslag. -/
  | beslag
  /-- `inroepbaarTegenVerkoper`: hoger in rang dan de hypotheek van de verkoper, zodat hij het moet dulden (`Rangrecht.gaatVoor`). -/
  | anderBeperktRecht (inroepbaarTegenVerkoper : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:273 lid 1: vervalt het? Door de levering "en de voldoening van de koopprijs", dus pas als allebei er zijn. Alle hypotheken vervallen, ook die van een hogere rang dan de verkoper. -/
@[artikel "3:273" 1]
def RechtOpVerkocht.vervalt (r : RechtOpVerkocht) (geleverd koopprijsVoldaan : Bool) : Bool := geleverd && koopprijsVoldaan && match r with
  | .hypotheek | .beslag => true
  | .anderBeperktRecht b => !b

/-- **De koper van een geveild huis krijgt het vrij van alle hypotheken en beslagen, maar niet vrij van een ouder recht van overpad.** Bij pand is dat anders: daar blijven hogere pandrechten rusten (art. 3:248 lid 3). -/
theorem art3_273_zuivering (g v : Bool) : RechtOpVerkocht.hypotheek.vervalt g v = (g && v) ∧ RechtOpVerkocht.beslag.vervalt g v = (g && v) ∧ (RechtOpVerkocht.anderBeperktRecht false).vervalt g v = (g && v) ∧ (RechtOpVerkocht.anderBeperktRecht true).vervalt g v = false ∧ art3_248_blijftRusten 0 1 = true := by cases g <;> cases v <;> decide

/-- **Wie de koopprijs aan de bank betaalt en niet aan de notaris, houdt de hypotheken op zijn huis**, en wie een euro te weinig betaalt ook (art. 3:270 lid 1 en 3:273 lid 1). -/
theorem art3_273_nietBetaald : let e : Executie := { koopprijs := 300, kosten := 10, hypotheken := [voorbeeldhypotheek 1 "A" 150] }; let weg (openbaar : Bool) (aan : Koopprijsontvanger) (n : Nat) := RechtOpVerkocht.hypotheek.vervalt true (e.koopprijsVoldaan openbaar aan n)
    weg true .veilingnotaris 300 = true ∧ weg true .veilingnotaris 299 = false ∧ weg true .aktenotaris 300 = false ∧ weg false .aktenotaris 300 = true ∧ weg false .veilingnotaris 300 = false ∧ weg true .ander 300 = false ∧ weg false .ander 300 = false := by decide

/-- **Een vruchtgebruik van vóór de hypotheek overleeft de veiling, tenzij de weduwe haar plaats aan de bank afstond** (art. 3:262 lid 2). -/
theorem art3_273_rangwissel : let v : Rangrecht := { nummer := 1, houder := "weduwe", soort := .vruchtgebruik, inschrijving := { tijdstip := 2020, akteDag := 1 } }; let h := (voorbeeldhypotheek 2021 "bank" 100).toRangrecht; let recht (w : List Rangwisseling) := RechtOpVerkocht.anderBeperktRecht (v.gaatVoor h w == some true)
    (recht []).vervalt true true = false ∧ (recht [{ hoger := 2021, lager := 1 }]).vervalt true true = true := by decide

/-- Art. 3:273 lid 2: krijgt de koper de verklaring dat hypotheken, beslagen en beperkte rechten zijn vervallen? Hij legt aan de voorzieningenrechter van de plaats waar het goed geheel of grotendeels ligt, bewijs over dat volgens de voorschriften is verkocht en dat de koopprijs in handen van de notaris is gestort. -/
@[artikel "3:273" 2]
def art3_273_verklaringVerstrekt (bevoegdeRechter bewijsRegelmatigeVerkoop bewijsStorting : Bool) : Bool := bevoegdeRechter && bewijsRegelmatigeVerkoop && bewijsStorting

/-- Art. 3:273 lid 3: machtigt de verstrekte verklaring tot doorhaling van de inschrijving van dit recht? Als zij "bij of na de levering" is ingeschreven, en alleen voor hypotheken en beslagen. Of er regelmatig is verkocht, beoordeelde de rechter; de bewaarder doet dat niet over. -/
@[artikel "3:273" 3]
def RechtOpVerkocht.doorhalen (r : RechtOpVerkocht) (verklaringIngeschreven : Option Dag) (levering : Dag) : Bool := (r == .hypotheek || r == .beslag) && verklaringIngeschreven.any (levering ≤ ·)

/-- **Met de verklaring van de rechter gaan de hypotheken en beslagen uit het register, maar een vervallen vruchtgebruik niet.** Dezelfde grens als bij een waardeloze inschrijving (art. 3:28 lid 2 en 3:29 lid 4). De verklaring moet zijn ingeschreven, op of na de dag van levering. -/
theorem art3_273_doorhaling (d : Dag) (a b c : Bool) (i : Option Dag) : [RechtOpVerkocht.hypotheek, .beslag, .anderBeperktRecht false, .anderBeperktRecht true].map (·.doorhalen (some d) d) = [true, true, false, false] ∧ RechtOpVerkocht.hypotheek.doorhalen (some d) (d + 1) = false ∧ RechtOpVerkocht.hypotheek.doorhalen none d = false ∧
    (RechtOpVerkocht.anderBeperktRecht c).doorhalen i d = (Waardeloosheid.vonnis true true).doorhalen false ∧ art3_273_verklaringVerstrekt a b c = (a && b && c) := by
  refine ⟨by simp [RechtOpVerkocht.doorhalen], by simp [RechtOpVerkocht.doorhalen, Nat.not_succ_le_self], rfl, rfl, rfl⟩

/-! ## Doorhalen na aflossing (art. 3:274 en 3:275) -/

/-- Wie een verklaring over de hypotheek kan moeten afgeven (art. 3:274 lid 1). -/
@[artikel "3:274" 1]
inductive Verklaringsplichtige where
  | schuldeiser
  /-- Wie een beperkt recht op de vordering heeft, zoals een pandhouder. -/
  | beperktGerechtigdeOpVordering
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:274 lid 1: moet hij bij authentieke akte verklaren dat de hypotheek is vervallen? Als zij is tenietgegaan, op verzoek en op kosten van de rechthebbende op het goed. -/
@[artikel "3:274" 1]
def Verklaringsplichtige.moetVerklaren (v : Verklaringsplichtige) (tenietgegaan verzochtDoorRechthebbende opDiensKosten : Bool) : Bool := v != .ander && tenietgegaan && verzochtDoorRechthebbende && opDiensKosten

/-- Art. 3:275: een volmacht voor zo'n verklaring moet schriftelijk zijn; anders dan voor het vestigen (art. 3:260 lid 3) hoeft zij niet authentiek te zijn. `none`: er trad geen gevolmachtigde op. -/
@[artikel "3:275"]
def art3_275_volmacht (schriftelijk : Option Bool) : Bool := schriftelijk.getD true

/-- Een verklaring dat de hypotheek is vervallen (art. 3:274 en 3:275). -/
@[artikel "3:274" 1, artikel "3:274" 2, artikel "3:275"]
structure Vervallenverklaring where
  /-- Bij authentieke akte. -/
  authentiek : Bool := true
  /-- Legde een gevolmachtigde haar af, dan of zijn volmacht schriftelijk was. -/
  volmachtSchriftelijk : Option Bool := none
  ingeschreven : Bool := true
  deriving DecidableEq, Repr

/-- Is de verklaring goed afgelegd: bij authentieke akte (art. 3:274 lid 1 en 4), en bij een gevolmachtigde met een schriftelijke volmacht (art. 3:275)? -/
@[artikel "3:274" 1, artikel "3:274" 4, artikel "3:275"]
def Vervallenverklaring.goedAfgelegd (v : Vervallenverklaring) : Bool := v.authentiek && art3_275_volmacht v.volmachtSchriftelijk

/-- Hoe de bewaarder tot doorhaling wordt gemachtigd (art. 3:274). -/
@[artikel "3:274" 1, artikel "3:274" 2, artikel "3:274" 3, artikel "3:274" 4]
inductive Royement where
  /-- Lid 1 en 2: de verklaring van de schuldeiser, en die van ieder die een beperkt recht op de vordering heeft. `none`: hij gaf er geen; ook dan staat hij in de lijst. -/
  | verklaringen (schuldeiser : Option Vervallenverklaring) (beperktGerechtigden : List (Option Vervallenverklaring))
  /-- Lid 3: geweigerd; dan een vonnis van de rechtbank, volgens art. 3:29. -/
  | doorRechter (inKrachtVanGewijsde ingeschreven : Bool)
  /-- Lid 4: vermenging: een verklaring van "hem aan wie het goed toebehoort", tenzij op de vordering een beperkt recht rust. -/
  | vermenging (verklaring : Vervallenverklaring) (vanEigenaar beperktRechtOpVordering : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:274: is de bewaarder gemachtigd? De verklaringen van lid 1 machtigen "dan tezamen", dus als zij er allemaal zijn en zijn ingeschreven (lid 2). Bij een vonnis (lid 3) geldt art. 3:29 lid 4: in kracht van gewijsde en ingeschreven. Leeskeuze: bij vermenging machtigt de verklaring zelf, omdat lid 4 geen inschrijving noemt. Andere lezing:
ook die verklaring moet eerst worden ingeschreven, zoals in lid 2. -/
@[artikel "3:274" 1, artikel "3:274" 2, artikel "3:274" 3, artikel "3:274" 4, artikel "3:275"]
def Royement.machtigt : Royement → Bool
  | .verklaringen s bs => (s :: bs).all (·.any fun v => v.goedAfgelegd && v.ingeschreven)
  | .doorRechter gewijsde ingeschreven => (Waardeloosheid.vonnis gewijsde ingeschreven).doorhalen true
  | .vermenging v vanEigenaar beperktRecht => v.goedAfgelegd && vanEigenaar && !beperktRecht

/-- **Aflossen haalt de hypotheek niet uit het register**: bij een hypotheek voor één lening is het recht zelf met de schuld al weg (art. 3:7 en 3:230), maar zonder verklaring van de bank is de bewaarder niet gemachtigd. De eigenaar kan die verklaring eisen als hij de kosten betaalt, en ook van een pandhouder op de vordering. -/
theorem art3_274_aflossen (bs : List (Option Vervallenverklaring)) (t v k : Bool) : art3_230_rustOpGeheel [0] = false ∧ (Royement.verklaringen none bs).machtigt = false ∧ Verklaringsplichtige.schuldeiser.moetVerklaren t v k = (t && v && k) ∧ Verklaringsplichtige.beperktGerechtigdeOpVordering.moetVerklaren t v k = (t && v && k) ∧ Verklaringsplichtige.ander.moetVerklaren t v k = false := by
  refine ⟨by decide, rfl, ?_, ?_, ?_⟩ <;> cases t <;> cases v <;> cases k <;> decide

/-- **Een akte van de bank in de la haalt de hypotheek niet weg**: zij moet authentiek zijn en zijn ingeschreven. Rust er een pandrecht op de vordering, dan moet ook de verklaring van de pandhouder in het register staan. Een pandhouder die niets verklaart, houdt de doorhaling tegen, ook als een andere pandhouder wel meewerkt. -/
theorem art3_274_lid2_inschrijven (a i : Bool) : let v : Vervallenverklaring := {}; let r (s : Vervallenverklaring) (bs : List (Option Vervallenverklaring)) := (Royement.verklaringen (some s) bs).machtigt
    r v [] = true ∧ r { v with authentiek := a, ingeschreven := i } [] = (a && i) ∧ r v [some { v with authentiek := a, ingeschreven := i }] = (a && i) ∧ r v [none] = false ∧ r v [some v, none] = false ∧ r v [none, some v] = false ∧ r v [some v, some v] = true := by cases a <;> cases i <;> decide

/-- **Ook met een gewonnen proces blijft de hypotheek staan zolang de bank nog in beroep kan, of het vonnis niet is ingeschreven** (art. 3:274 lid 3 en 3:29 lid 4). -/
theorem art3_274_lid3_vonnis (b : Bool) : (Royement.doorRechter false b).machtigt = false ∧ (Royement.doorRechter b false).machtigt = false ∧ (Royement.doorRechter true true).machtigt = true := by cases b <;> decide

/-- **Erft de bank het huis waarop zij hypotheek had, dan kan zij zelf verklaren dat de hypotheek weg is**, maar niet als haar vordering is verpand (lid 4). De verklaring van een ander helpt niet. -/
theorem art3_274_lid4_vermenging (i e b : Bool) : let v : Vervallenverklaring := { ingeschreven := i }
    (Royement.vermenging v e b).machtigt = (e && !b) ∧ (Royement.vermenging { v with authentiek := false } e b).machtigt = false ∧ (Royement.vermenging { v with volmachtSchriftelijk := some false } e b).machtigt = false := by cases i <;> cases e <;> cases b <;> decide

/-- **Voor het doorhalen is een briefje als volmacht genoeg, voor het vestigen moet men langs de notaris** (art. 3:275 en 3:260 lid 3). Een mondelinge volmacht telt voor geen van beide. -/
theorem art3_275_briefje : let r (s : Bool) := (Royement.verklaringen (some { volmachtSchriftelijk := some s }) []).machtigt
    r true = true ∧ r false = false ∧ (let h : Hypotheekakte := { goed := voorbeeldGrond, bedrag := some (.vast 100), volmacht := some { authentiek := false } }; h.gevestigd = false) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
