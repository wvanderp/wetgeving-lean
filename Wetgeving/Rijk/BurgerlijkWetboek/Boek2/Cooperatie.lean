import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.DigitaleVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening

/-!
# Burgerlijk Wetboek Boek 2, titel 3: coöperatie en onderlinge waarborgmaatschappij (art. 2:53a–2:63)

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>

Wat een coöperatie en een onderlinge zijn (art. 2:53), staat in `Boek2/Rechtsvormen.lean`; de raad van commissarissen bij de grote coöperatie in
`Boek2/CooperatieToezicht.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het verenigingsrecht geldt, met drie uitzonderingen (art. 2:53a) -/

/-- De bepalingen van titel 2 die art. 2:53a lid 1 uitzondert. -/
@[artikel "2:53a" 1]
inductive Verenigingsbepaling where
  /-- Art. 2:26 lid 3: "Een vereniging mag geen winst onder haar leden verdelen." -/
  | winstverbod
  /-- Art. 2:44 lid 2: registergoederen en zekerheid voor anderen alleen als de statuten het toelaten. -/
  | bijzondereOvereenkomsten
  /-- Art. 2:38 lid 6, 7, 9 en 10: wie over een digitale vergadering beslist, en de eisen daaraan. Lid 8, over stemmen vooraf, hoort er niet bij. -/
  | digitaleVergadering
  /-- Elke andere bepaling van titel 2. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:53a lid 1 en 2:26 lid 3: de bepaling geldt voor deze rechtsvorm. `titel3Anders`: titel 3 wijkt ervan af. -/
@[artikel "2:53a" 1, artikel "2:26" 3]
def Verenigingsbepaling.geldt (b : Verenigingsbepaling) (titel3Anders : Bool) : Rechtsvorm → Bool
  | .vereniging => true
  | .cooperatie | .onderlingeWaarborgmaatschappij => b == .andere && !titel3Anders
  | _ => false

/-- Art. 2:53a lid 1: mag het bestuur deze overeenkomst sluiten? De beperking van art. 2:44 lid 2 telt alleen waar zij geldt. -/
@[artikel "2:53a" 1]
def art2_53a_bestuursbevoegdheid (r : Rechtsvorm) (bijzonder statutairToegekend binnenBeperkingen : Bool) : Bool :=
  (art2_44_bestuursbevoegdheid (bijzonder && Verenigingsbepaling.bijzondereOvereenkomsten.geldt false r) statutairToegekend binnenBeperkingen false).1

/-- Art. 2:26 lid 3: "Een vereniging mag geen winst onder haar leden verdelen." Mag deze uitkering, wat dat verbod betreft? Een betaling die geen winst is, zoals een onkostenvergoeding, of een
gift aan een ander dan een lid valt erbuiten, en het verbod geldt niet voor de coöperatie en de onderlinge. -/
@[artikel "2:26" 3, artikel "2:53a" 1]
def art2_26_lid3_magUitkeren (r : Rechtsvorm) (isWinst aanLid : Bool) : Bool := !(Verenigingsbepaling.winstverbod.geldt false r && isWinst && aanLid)

/-- **Een sportclub kan de winst van de kantine niet onder de leden verdelen, een zuivelcoöperatie wel.** De club kan die winst wel weggeven en haar leden onkosten vergoeden. -/
theorem art2_26_lid3_winst : art2_26_lid3_magUitkeren .vereniging true true = false ∧ art2_26_lid3_magUitkeren .vereniging true false = true ∧
    art2_26_lid3_magUitkeren .vereniging false true = true ∧ art2_26_lid3_magUitkeren .cooperatie true true = true := by decide

/-- **Een coöperatie mag winst uitkeren en zonder toestemming in de statuten een pand kopen; een vereniging mag dat allebei niet.** -/
theorem art2_53a_verschil : Verenigingsbepaling.winstverbod.geldt false .vereniging = true ∧ Verenigingsbepaling.winstverbod.geldt false .cooperatie = false ∧
    Verenigingsbepaling.andere.geldt false .onderlingeWaarborgmaatschappij = true ∧ Verenigingsbepaling.andere.geldt true .cooperatie = false ∧
    art2_53a_bestuursbevoegdheid .cooperatie true false true = true ∧ art2_53a_bestuursbevoegdheid .vereniging true false true = false ∧
    art2_53a_bestuursbevoegdheid .cooperatie true false false = false := by decide

/-- Art. 2:53a lid 1 en 3: mag deze rechtspersoon in deze vorm vergaderen? Bij de vereniging beslist de algemene vergadering met een machtiging (art. 2:38 lid 6), bij de coöperatie en de onderlinge staat het in de
statuten (art. 2:227a lid 1). `statuten`: wat zij over deze vorm bepalen, toelaten of verbieden. Voor een andere rechtsvorm zegt dit artikel niets (`none`). -/
@[artikel "2:53a" 1, artikel "2:53a" 3]
def art2_53a_vormToegestaan (r : Rechtsvorm) (statuten : Option Bool) (gemachtigdDoorVergadering : Bool) (v : Toegangsvorm) : Option Bool :=
  if Verenigingsbepaling.digitaleVergadering.geldt false r then some (art2_38_toegestaan statuten gemachtigdDoorVergadering v)
  else if r == .cooperatie || r == .onderlingeWaarborgmaatschappij then some (art2_53a_lid3_toegestaan (if statuten == some true then [v] else []) v) else none

/-- **De leden van een vereniging kunnen met één besluit online gaan vergaderen; die van een coöperatie moeten eerst de statuten wijzigen.** -/
theorem art2_53a_machtigingNietGenoeg (v : Toegangsvorm) (h : v.elektronisch = true) : art2_53a_vormToegestaan .vereniging none true v = some true ∧ art2_53a_vormToegestaan .cooperatie none true v = some false ∧
    art2_53a_vormToegestaan .vereniging (some false) true v = some false ∧ art2_53a_vormToegestaan .onderlingeWaarborgmaatschappij (some true) false v = some true ∧ art2_53a_vormToegestaan .stichting (some true) true v = none := by cases v <;> first | exact absurd h (by decide) | decide

/-- Art. 2:53a lid 3 met 2:227a lid 1 tot en met 3: iemand kan op afstand meedoen aan een vergadering van een coöperatie of onderlinge: de statuten laten de vorm toe, het middel voldoet, en geen voorwaarde staat in de weg. Een voorwaarde die niet in de statuten zelf staat, moet "bij de
oproeping bekend gemaakt" zijn, zoals bij de vereniging. Wat de oproeping over de procedure zegt, staat in `oproepingNoemtProcedure`. -/
@[artikel "2:53a" 3, artikel "2:227a" 1, artikel "2:227a" 2, artikel "2:227a" 3]
def art2_53a_lid3_opAfstand (inStatuten : List Toegangsvorm) (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List Communicatievoorwaarde) : Bool :=
  v.elektronisch && art2_53a_lid3_toegestaan inStatuten v && m.voldoet metStemrecht && voorwaarden.all (·.houdtNietTegen)

/-- **Bij een coöperatie gelden voor meedoen op afstand dezelfde eisen als bij een bv**: stemmen, meepraten, en een technische eis alleen als hij in de statuten of de oproeping staat. -/
theorem art2_53a_lid3_online : let eis : Communicatievoorwaarde := {}; let f := art2_53a_lid3_opAfstand [.hybride]
    f .hybride {} true [eis] = true ∧ f .hybride {} true [{ eis with bijOproepingBekend := true }] = false ∧ f .hybride { stemt := false } true [] = false ∧ f .hybride { beraadslaagt := false } true [] = false ∧ f .digitaal {} true [] = false ∧
    f .fysiek {} true [] = false := by decide

/-- Art. 2:53a lid 2: de regels over het bezoldigingsbeleid van art. 2:135 gelden ook hier. -/
@[artikel "2:53a" 2]
def art2_53a_lid2_bezoldigingsbeleid (r : Rechtsvorm) (bankZonderVrijstelling verzekeringsmaatschappij : Bool) : Bool :=
  (r == .cooperatie && bankZonderVrijstelling) || (r == .onderlingeWaarborgmaatschappij && verzekeringsmaatschappij)

vereist WetOpHetFinancieelToezicht art "3:111" lid 1 voor art2_53a_lid2_bezoldigingsbeleid omdat "vrijstelling van een coöperatieve bank"

/-- **Alleen de coöperatieve bank en de onderlinge verzekeraar moeten een beloningsbeleid voorleggen**, een zuivelcoöperatie niet, en een bank die is
vrijgesteld evenmin. -/
theorem art2_53a_lid2_wie (r : Rechtsvorm) (bank verzekeraar : Bool) : art2_53a_lid2_bezoldigingsbeleid r bank verzekeraar = true ↔
    (r = .cooperatie ∧ bank = true) ∨ (r = .onderlingeWaarborgmaatschappij ∧ verzekeraar = true) := by
  cases r <;> cases bank <;> cases verzekeraar <;> decide

/-! ## Oprichting, naam en aansprakelijkheid (art. 2:54–2:56) -/

/-- Wat de leden volgens de statuten bijdragen in een tekort (art. 2:55 en 2:56 lid 1). -/
@[artikel "2:55" 1, artikel "2:56" 1]
inductive Bijdrageregeling where
  | wettelijk
  /-- Tot een maximum per lid. -/
  | beperkt (maximum : Nat)
  | uitgesloten
  deriving DecidableEq, Repr

/-- De letters aan het slot van de naam. -/
@[artikel "2:54" 2, artikel "2:56" 1]
inductive Naamletters where
  /-- W.A.: wettelijke aansprakelijkheid. -/ | wa
  /-- B.A.: beperkte aansprakelijkheid. -/ | ba
  /-- U.A.: uitsluiting van aansprakelijkheid. -/ | ua
  deriving DecidableEq, Repr

/-- Art. 2:56 lid 1: de letters die bij de regeling horen. -/
@[artikel "2:56" 1]
def Bijdrageregeling.letters : Bijdrageregeling → Naamletters
  | .wettelijk => .wa
  | .beperkt _ => .ba
  | .uitgesloten => .ua

/-- De naam van een coöperatie of onderlinge. -/
@[artikel "2:54" 2]
structure Ledennaam where
  cooperatief : Bool := false
  onderling : Bool := false
  wederkerig : Bool := false
  letters : Option Naamletters := none
  deriving DecidableEq, Repr

/-- Art. 2:54 lid 2: het verplichte woord staat in de naam, en de juiste letters staan aan het slot. -/
@[artikel "2:54" 2]
def Ledennaam.voldoet (n : Ledennaam) (r : Rechtsvorm) (b : Bijdrageregeling) : Bool :=
  (match r with
    | .cooperatie => n.cooperatief
    | .onderlingeWaarborgmaatschappij => n.onderling || n.wederkerig
    | _ => false) && n.letters == some b.letters

/-- Art. 2:54 lid 1 en 2:4 lid 1: zij ontstaat door een meerzijdige rechtshandeling bij notariële akte. -/
@[artikel "2:54" 1]
def art2_54_lid1_ontstaat (meerzijdig akteOndertekend : Bool) : Bool := meerzijdig && art2_4_ontstaan true akteOndertekend false false

/-- Art. 2:56 lid 1: het hoogste bedrag waarvoor een lid aansprakelijk is; `none`: er is geen grens. Uitsluiting en maximum helpen hem alleen als de bijbehorende letters in de naam
staan. -/
@[artikel "2:56" 1]
def Bijdrageregeling.grens (b : Bijdrageregeling) (n : Ledennaam) : Option Nat :=
  if n.letters != some b.letters then none else match b with
    | .wettelijk => none
    | .beperkt m => some m
    | .uitgesloten => some 0

/-- Art. 2:56 lid 1: wat een lid ten hoogste betaalt van zijn aandeel in het tekort. -/
@[artikel "2:56" 1]
def Bijdrageregeling.teBetalen (b : Bijdrageregeling) (n : Ledennaam) (aandeel : Nat) : Nat := (b.grens n).elim aandeel (min · aandeel)

/-- **Zonder "U.A." achter de naam betaalt het lid toch mee**, wat de statuten ook uitsluiten. Met de letters betaalt het niets, en bij "B.A." tot het maximum. -/
theorem art2_56_letters (a m : Nat) : Bijdrageregeling.uitgesloten.teBetalen { cooperatief := true } a = a ∧
    Bijdrageregeling.uitgesloten.teBetalen { cooperatief := true, letters := some .ua } a = 0 ∧
    (Bijdrageregeling.beperkt m).teBetalen { cooperatief := true, letters := some .ba } a = min m a ∧
    (Bijdrageregeling.beperkt m).teBetalen { cooperatief := true, letters := some .ua } a = a := by
  simp [Bijdrageregeling.teBetalen, Bijdrageregeling.grens, Bijdrageregeling.letters]

/-- **Een onderlinge heet onderling of wederkerig, een coöperatie coöperatief**, en de letters moeten kloppen met de statuten. Een overeenkomst zonder notaris levert er geen op. -/
theorem art2_54_naam : Ledennaam.voldoet { cooperatief := true, letters := some .ua } .cooperatie .uitgesloten = true ∧
    Ledennaam.voldoet { cooperatief := true, letters := some .ua } .cooperatie (.beperkt 100) = false ∧
    Ledennaam.voldoet { cooperatief := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = false ∧
    Ledennaam.voldoet { wederkerig := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = true ∧
    Ledennaam.voldoet { onderling := true, letters := some .wa } .onderlingeWaarborgmaatschappij .wettelijk = true ∧
    Ledennaam.voldoet { onderling := true } .onderlingeWaarborgmaatschappij .wettelijk = false ∧
    art2_54_lid1_ontstaat true false = false ∧ art2_54_lid1_ontstaat false true = false ∧ art2_54_lid1_ontstaat true true = true := by decide

/-- Waarin een coöperatie of onderlinge haar naam gebruikt (art. 2:56 lid 2). -/
@[artikel "2:56" 2]
inductive Ledennaamgebruik where
  | uiting (u : Uiting)
  /-- Bijvoorbeeld aan de telefoon of op een vergadering. Art. 2:75 lid 1 noemt voor de nv alleen stukken en aankondigingen, art. 2:56 lid 2 kent die grens niet. -/
  | mondeling
  deriving DecidableEq, Repr

/-- Art. 2:56 lid 2: hier moet zij "haar naam volledig" voeren: overal, "behoudens in telegrammen en reclames". -/
@[artikel "2:56" 2]
def Ledennaamgebruik.volledig : Ledennaamgebruik → Bool
  | .uiting u => u.volledigeNaam
  | .mondeling => true

/-- **Op een factuur moet de hele naam staan, met de letters; in een reclame hoeft dat niet.** Ook wie voor de coöperatie spreekt, noemt de hele naam. -/
theorem art2_56_lid2_reclame (g : Ledennaamgebruik) : g.volledig = false ↔ g = .uiting .telegramOfReclame := by
  rcases g with u | _
  · cases u <;> decide
  · decide

/-- Een lid of oud-lid bij de ontbinding. -/
@[artikel "2:55" 1, artikel "2:55" 2, artikel "2:55" 3]
structure Tekortlid where
  /-- "de in de statuten aangegeven maatstaf", bijvoorbeeld de geleverde liters melk. -/
  maatstaf : Nat := 0
  /-- De dag waarop het lidmaatschap eindigde; `none`: hij is nog lid. -/
  geeindigd : Option Dag := none
  /-- Hoeveel er op hem te verhalen is; `none`: alles wat hij verschuldigd is. -/
  verhaalbaar : Option Nat := none
  deriving DecidableEq, Repr

/-- De ontbinding en wat de statuten over een tekort bepalen (art. 2:55 lid 1 en 2 en 2:56 lid 1). -/
@[artikel "2:55" 1, artikel "2:55" 2, artikel "2:56" 1]
structure Tekortregeling where
  ontbonden : Dag
  /-- De dag van de faillietverklaring, als zij daarna "door haar insolventie" is ontbonden. -/
  failliet : Option Dag := none
  /-- De termijn in de statuten, in maanden. Een kortere dan een jaar werkt niet. -/
  statutenMaanden : Nat := 0
  maatstafInStatuten : Bool := false
  bijdrage : Bijdrageregeling := .wettelijk
  naam : Ledennaam := {}
  deriving DecidableEq, Repr

/-- Art. 2:55 lid 1: hij is aansprakelijk: nog lid, of minder dan een jaar weg (of langer, als de statuten dat bepalen). Bij ontbinding door insolventie telt de dag van de
faillietverklaring. -/
@[artikel "2:55" 1]
def Tekortlid.aansprakelijk (l : Tekortlid) (t : Tekortregeling) : Bool :=
  l.geeindigd.all fun g => decide (t.failliet.getD t.ontbonden < Kalender.maandenLater g (max 12 t.statutenMaanden))

/-- Art. 2:55 lid 3, tweede en derde zin: de vereffenaars mogen van verhaal afzien als het niets zou opleveren; staat de vereffening onder wettelijk toezicht, dan alleen met machtiging. -/
@[artikel "2:55" 3]
def art2_55_lid3_magAfzien (geenBateTeVerwachten onderToezicht machtiging : Bool) : Bool := geenBateTeVerwachten && (!onderToezicht || machtiging)

/-- Art. 2:55 lid 3, tweede zin: zien de vereffenaars bevoegd van verhaal op hem af, dan dragen de anderen zijn deel, net als wanneer er niets te halen valt. -/
@[artikel "2:55" 3]
def Tekortlid.naAfzien (l : Tekortlid) (geenBateTeVerwachten onderToezicht machtiging : Bool) : Tekortlid :=
  if art2_55_lid3_magAfzien geenBateTeVerwachten onderToezicht machtiging then { l with verhaalbaar := some 0 } else l

/-- Een lid tijdens de omslag: zijn gewicht (0 zodra er niet meer op hem te verhalen is), wat er op hem te verhalen is en wat hij al draagt. -/
structure Omslagdeel where
  gewicht : Nat
  verhaalbaar : Option Nat
  draagt : Nat := 0
  deriving DecidableEq, Repr

/-- Hij krijgt er een deel bij, tot het maximum van art. 2:56. Uitkomst: zijn nieuwe stand, en "het ontbrekende" dat niet op hem te verhalen is. -/
@[artikel "2:55" 3, artikel "2:56" 1]
def Omslagdeel.draagBij (d : Omslagdeel) (grens : Option Nat) (extra : Nat) : Omslagdeel × Nat :=
  let schuld := grens.elim (d.draagt + extra) (min · (d.draagt + extra))
  let betaalt := d.verhaalbaar.elim schuld (min · schuld)
  ({ d with draagt := betaalt, gewicht := if betaalt < schuld then 0 else d.gewicht }, schuld - betaalt)

/-- Art. 2:55 lid 3: verdeelt een bedrag naar gewicht, en daarna telkens het ontbrekende over de overigen. -/
@[artikel "2:55" 3]
def omslagronden (grens : Option Nat) : Nat → Nat → List Omslagdeel → List Nat
  | 0, _, ds => ds.map (·.draagt)
  | n + 1, bedrag, ds =>
    let r := ds.map fun d => d.draagBij grens (bedrag * d.gewicht / (ds.map (·.gewicht)).sum)
    omslagronden grens n (r.map (·.2)).sum (r.map (·.1))

/-- Art. 2:55 lid 1–3 en 2:56 lid 1: wat er van het tekort op ieder wordt verhaald. Wie aansprakelijk is, draagt naar de maatstaf uit de statuten of anders voor een gelijk deel, tot het
maximum uit de statuten. "Voor het ontbrekende" zijn de overigen aansprakelijk, naar evenredigheid. Wat iemand door dat maximum niet verschuldigd is, ontbreekt niet en gaat dus niet naar de anderen. In elke
ronde valt er iemand af, dus er zijn hooguit zoveel ronden als leden. -/
@[artikel "2:55" 1, artikel "2:55" 2, artikel "2:55" 3, artikel "2:56" 1]
def art2_55_omslag (t : Tekortregeling) (tekort : Nat) (leden : List Tekortlid) : List Nat :=
  omslagronden (t.bijdrage.grens t.naam) leden.length tekort
    (leden.map fun l => { gewicht := if !l.aansprakelijk t then 0 else if t.maatstafInStatuten then l.maatstaf else 1, verhaalbaar := l.verhaalbaar })

/-- Art. 2:55 lid 4 en 2:56 lid 1: wat een lid direct moet betalen: zijn aandeel in het geraamde tekort "vermeerderd met 50 ten honderd, of zoveel minder als de vereffenaars voldoende
achten", maar nooit meer dan het maximum uit de statuten. `opslag`: het percentage dat de vereffenaars kiezen. -/
@[artikel "2:55" 4, artikel "2:56" 1]
def art2_55_lid4_voorschot (b : Bijdrageregeling) (n : Ledennaam) (geraamdAandeel opslag : Nat) : Nat := b.teBetalen n (geraamdAandeel * (100 + min opslag 50) / 100)

/-- Art. 2:55 lid 5: een lid mag deze schuld niet verrekenen, ook niet als art. 6:127 dat verder toelaat. -/
@[artikel "2:55" 5]
def art2_55_lid5_magVerrekenen (t : Tegenvordering) (schuldUitTekort : Bool) : Bool := t.magVerrekenen && !schuldUitTekort

private theorem Omslagdeel.draagBij_nietMeer (d : Omslagdeel) (grens : Option Nat) (e : Nat) :
    (d.draagBij grens e).1.draagt + (d.draagBij grens e).2 ≤ d.draagt + e := by
  rcases d with ⟨w, v, b⟩
  cases grens <;> cases v <;> simp only [Omslagdeel.draagBij, Option.elim] <;> omega

private theorem draagBij_som (grens : Option Nat) (f : Omslagdeel → Nat) (ds : List Omslagdeel) :
    ((ds.map fun d => d.draagBij grens (f d)).map (·.1.draagt)).sum + ((ds.map fun d => d.draagBij grens (f d)).map (·.2)).sum ≤ (ds.map (·.draagt)).sum + (ds.map f).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have h := d.draagBij_nietMeer grens (f d)
    simp only [List.map_cons, List.sum_cons]; omega

private theorem omslagronden_nietMeer (grens : Option Nat) (n bedrag : Nat) (ds : List Omslagdeel) :
    (omslagronden grens n bedrag ds).sum ≤ (ds.map (·.draagt)).sum + bedrag := by
  induction n generalizing bedrag ds with
  | zero => simp [omslagronden]
  | succ n ih =>
    have h1 := draagBij_som grens (fun d => bedrag * d.gewicht / (ds.map (·.gewicht)).sum) ds
    have h2 := evenredig_nietMeer bedrag (ds.map (·.gewicht))
    simp only [evenredig, List.map_map, Function.comp_def] at h2
    refine Nat.le_trans (ih _ _) ?_
    simp only [List.map_map, Function.comp_def] at h1 ⊢
    omega

/-- **De omslag brengt nooit meer op dan het tekort.** -/
theorem art2_55_nietMeer (t : Tekortregeling) (n : Nat) (ls : List Tekortlid) : (art2_55_omslag t n ls).sum ≤ n := by
  refine Nat.le_trans (omslagronden_nietMeer _ _ _ _) ?_
  have h : ∀ f : Tekortlid → Omslagdeel, (∀ l, (f l).draagt = 0) → ((ls.map f).map (·.draagt)).sum = 0 := by
    intro f hf; induction ls with
    | nil => rfl
    | cons l ls ih => rw [List.map_cons, List.map_cons, List.sum_cons, hf, ih]
  rw [h _ fun _ => rfl]; omega

/-- **Kan één lid niet alles betalen, dan betalen de anderen wat ontbreekt.** Drie gelijke leden dragen ieder 300 van een tekort van 900. Is er bij een van hen niets te halen, dan dragen de anderen 450; is er 100 te halen, dan
400. Komt een ander daardoor zelf tekort, dan schuift ook dat door. Zonder maatstaf telt ieder even zwaar, met een maatstaf naar gebruik. -/
theorem art2_55_uitvaller : let t : Tekortregeling := { ontbonden := Datum.nr ⟨2026, 3, 1⟩ }; let m : Tekortregeling := { t with maatstafInStatuten := true }
    art2_55_omslag t 900 [{}, {}, {}] = [300, 300, 300] ∧ art2_55_omslag t 900 [{}, {}, { verhaalbaar := some 0 }] = [450, 450, 0] ∧
    art2_55_omslag t 900 [{}, {}, { verhaalbaar := some 100 }] = [400, 400, 100] ∧ art2_55_omslag t 900 [{}, { verhaalbaar := some 350 }, { verhaalbaar := some 100 }] = [450, 350, 100] ∧
    art2_55_omslag m 900 [{ maatstaf := 1 }, { maatstaf := 2 }] = [300, 600] ∧ art2_55_omslag m 900 [{ maatstaf := 1 }, { maatstaf := 2, verhaalbaar := some 0 }] = [900, 0] ∧
    art2_55_omslag t 900 [{}, ({} : Tekortlid).naAfzien true true false] = [450, 450] ∧ art2_55_omslag t 900 [{}, ({} : Tekortlid).naAfzien true true true] = [900, 0] ∧
    art2_55_lid3_magAfzien true true false = false ∧ art2_55_lid3_magAfzien true false false = true ∧ art2_55_lid3_magAfzien false true true = false := by decide +kernel

/-- **Wie al jaren weg is, betaalt niet mee, en bij "B.A." betaalt niemand meer dan het maximum**, ook niet voor een ander. Wat boven iemands eigen maximum uitkomt, blijft ongedekt; bij "U.A." is dat het hele
tekort. Van 1200 dragen drie leden naar maatstaf 600, 400 en 200, met een maximum van 500. Is er bij de derde niets te halen, dan komt van zijn 200 twee vijfde bij de tweede, die dan 480 draagt. De 100 die de eerste boven zijn maximum uitkomt, krijgt de tweede
er niet bij. -/
theorem art2_55_omslag_wie : let t : Tekortregeling := { ontbonden := Datum.nr ⟨2026, 3, 1⟩ }
    let ba : Tekortregeling := { t with bijdrage := .beperkt 400, naam := { cooperatief := true, letters := some .ba } }
    art2_55_omslag t 900 [{}, { geeindigd := some (Datum.nr ⟨2016, 3, 1⟩) }] = [900, 0] ∧ art2_55_omslag t 900 [{}, { geeindigd := some (Datum.nr ⟨2025, 9, 1⟩) }] = [450, 450] ∧
    art2_55_omslag ba 900 [{}, {}, { verhaalbaar := some 0 }] = [400, 400, 0] ∧ art2_55_omslag { ba with naam := {} } 900 [{}, {}, { verhaalbaar := some 0 }] = [450, 450, 0] ∧
    art2_55_omslag { ba with maatstafInStatuten := true } 900 [{ maatstaf := 2 }, { maatstaf := 1 }] = [400, 300] ∧
    art2_55_omslag { ba with maatstafInStatuten := true, bijdrage := .beperkt 500 } 1200 [{ maatstaf := 3 }, { maatstaf := 2 }, { maatstaf := 1, verhaalbaar := some 0 }] = [500, 480, 0] ∧
    art2_55_omslag { t with bijdrage := .uitgesloten, naam := { letters := some .ua } } 900 [{}, {}] = [0, 0] := by decide +kernel

/-- **Weglopen voor de storm helpt als je er een vol jaar eerder bij bent.** Wie op 1 maart 2025 opzegde, is op 28 februari 2026 nog aansprakelijk en op 1 maart 2026 niet meer; bij
een faillissement telt de dag van de faillietverklaring, en de statuten kunnen de termijn alleen langer maken, bijvoorbeeld achttien maanden. -/
theorem art2_55_lid1_jaar : let l : Tekortlid := { geeindigd := some (Datum.nr ⟨2025, 3, 1⟩) }; let op (j m d : Nat) (n : Nat) : Tekortregeling := { ontbonden := Datum.nr ⟨j, m, d⟩, statutenMaanden := n }
    l.aansprakelijk (op 2026 2 28 0) = true ∧ l.aansprakelijk (op 2026 3 1 0) = false ∧ l.aansprakelijk (op 2026 8 31 18) = true ∧ l.aansprakelijk (op 2026 9 1 18) = false ∧
    l.aansprakelijk (op 2026 2 28 6) = true ∧ l.aansprakelijk { op 2027 3 1 0 with failliet := some (Datum.nr ⟨2025, 9, 1⟩) } = true ∧
    ({} : Tekortlid).aansprakelijk (op 2027 3 1 0) = true := by decide +kernel

/-- **Het voorschot is hooguit anderhalf keer het geraamde aandeel, en wegstrepen tegen een eigen vordering kan niet.** Bij "B.A." blijft ook het voorschot onder het maximum. -/
theorem art2_55_voorschot (a o : Nat) (t : Tegenvordering) : art2_55_lid4_voorschot .wettelijk {} a o ≤ a * 150 / 100 ∧ art2_55_lid4_voorschot .wettelijk {} 200 80 = 300 ∧
    art2_55_lid4_voorschot .wettelijk {} 200 10 = 220 ∧ art2_55_lid4_voorschot (.beperkt 100) { letters := some .ba } 100 50 = 100 ∧
    art2_55_lid5_magVerrekenen t true = false ∧ art2_55_lid5_magVerrekenen t false = t.magVerrekenen := by
  refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_left a (by omega)), by decide, by decide, by decide, by simp [art2_55_lid5_magVerrekenen], by simp [art2_55_lid5_magVerrekenen]⟩

/-! ## De jaarrekening (art. 2:58) -/

/-- Art. 2:58 lid 1: de laatste dag voor het opmaken en ter inzage leggen (zes maanden, met hooguit vier maanden uitstel) en de laatste dag voor de vergadering die de
jaarrekening vaststelt (een maand later). -/
@[artikel "2:58" 1]
def art2_58_termijnen (eindeBoekjaar : Dag) (verlening : Nat) (bijzondereOmstandigheden : Bool) : Dag × Dag :=
  let opmaak := opmaakUiterlijk eindeBoekjaar 6 4 verlening bijzondereOmstandigheden
  (opmaak, uiterlijkNaAfloop opmaak 1)

/-- De jaarstukken van een coöperatie of onderlinge. -/
@[artikel "2:58" 1, artikel "2:58" 2, artikel "2:58" 3]
structure Ledenjaarstukken where
  ondertekendDoorAllen : Bool
  /-- "onder opgave van reden melding gemaakt" van een ontbrekende handtekening. -/
  redenOntbrekendGemeld : Bool := false
  /-- Het bestuursverslag ligt ook ter inzage. Of dat op tijd was, zegt `art2_58_lid1_opTijd`. -/
  metBestuursverslag : Bool := true
  /-- Vanaf de oproep op kantoor aanwezig, en de leden krijgen kosteloos een afschrift. -/
  vanafOproepMetGratisAfschrift : Bool := true
  /-- Een groepsmaatschappij die art. 2:403 gebruikt. -/
  groepsvrijstelling : Bool := false
  /-- De gegevens van art. 2:392 lid 1 waarvoor aanleiding is (`overigeGegevensCompleet`). -/
  doenZichVoor : List OverigGegeven := []
  overigeGegevens : List OverigGegeven := []
  deriving DecidableEq, Repr

/-- Art. 2:58 lid 1–3 2:396 lid 7 en 2:403 lid 3: de stukken voldoen. Het bestuursverslag en de overige gegevens van art. 2:392 mogen ontbreken bij een kleine rechtspersoon of met de
groepsvrijstelling. -/
@[artikel "2:58" 1, artikel "2:58" 2, artikel "2:58" 3]
def Ledenjaarstukken.voldoen (s : Ledenjaarstukken) (g : Grootte) : Bool :=
  (s.ondertekendDoorAllen || s.redenOntbrekendGemeld) && (s.metBestuursverslag || !bestuursverslagNodig g s.groepsvrijstelling) && s.vanafOproepMetGratisAfschrift &&
    overigeGegevensCompleet .cooperatie g s.groepsvrijstelling s.doenZichVoor s.overigeGegevens

/-- Wanneer het bestuur deed wat art. 2:58 lid 1 vraagt; `none`: nog niet. -/
@[artikel "2:58" 1]
structure Ledenjaarrekening where
  /-- De jaarrekening is opgemaakt en ligt voor de leden ter inzage. -/
  terInzage : Option Dag
  /-- Het bestuursverslag ligt voor de leden ter inzage. -/
  bestuursverslag : Option Dag := none
  /-- De algemene vergadering die de jaarrekening moet vaststellen. -/
  vergadering : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:58 lid 1: op tijd: (de jaarrekening en, "Binnen deze termijn", het bestuursverslag als dat nodig is; de vergadering "uiterlijk een maand na afloop van de termijn"). -/
@[artikel "2:58" 1]
def art2_58_lid1_opTijd (j : Ledenjaarrekening) (g : Grootte) (groepsvrijstelling : Bool) (eindeBoekjaar : Dag) (verlening : Nat) (bijzondereOmstandigheden : Bool) : Bool × Bool :=
  let (opmaak, vergadering) := art2_58_termijnen eindeBoekjaar verlening bijzondereOmstandigheden
  (j.terInzage.any (· ≤ opmaak) && (!bestuursverslagNodig g groepsvrijstelling || j.bestuursverslag.any (· ≤ opmaak)), j.vergadering.any (· ≤ vergadering))

/-- Art. 2:58 lid 1: er is een kascommissie nodig (art. 2:48 lid 2). -/
@[artikel "2:58" 1]
def art2_58_kascommissieNodig (raadAanwezig : Bool) (verklaring : Option Controleverklaring) : Bool := !art2_48_kascommissie raadAanwezig verklaring 0 false false false

/-- Art. 2:58 lid 1: "De jaarrekening wordt vastgesteld door de algemene vergadering." Na een besluit van dit orgaan: (de jaarrekening is vastgesteld, een bestuurder of commissaris heeft kwijting). Vaststelling "strekt niet
tot kwijting"; daarvoor is een eigen besluit nodig. -/
@[artikel "2:58" 1]
def art2_58_vaststelling (door : OrgaanVereniging) (kwijtingApartVerleend : Bool) : Bool × Bool := (door == .algemeneVergadering, kwijtingApartVerleend)

/-- Art. 2:58 lid 5: de minister kan ontheffing geven, op verzoek en om gewichtige redenen. De regels over een beschikking van rechtswege (afdeling 4.1.3.3 Awb) gelden, net als
bij art. 2:49 lid 6. -/
@[artikel "2:58" 5]
def art2_58_ontheffing (verzocht gewichtigeRedenen : Bool) : Bool := art2_49_ontheffingMogelijk verzocht gewichtigeRedenen

vereist AlgemeneWetBestuursrecht art "4:20b" voor art2_58_ontheffing omdat "art. 2:58 lid 5: afdeling 4.1.3.3 over een beschikking van rechtswege"

/-- **Een coöperatie heeft dezelfde termijnen als een grote vereniging.** Een klein bedrijf in de vorm van een coöperatie moet er dus aan voldoen waar een kleine vereniging alleen
art. 2:48 heeft. -/
theorem art2_58_alsVereniging (f : Ondernemingsfeiten) (e v : Nat) (b : Bool) (h : art2_360_titel9 f .vereniging = true) :
    art2_49_termijnen f e v b = some (art2_58_termijnen e v b) := by
  simp [art2_49_termijnen, art2_58_termijnen, opmaakUiterlijk, h]

/-- **Over 2025 is 30 juni 2026 de laatste dag, met uitstel 31 oktober**, ook als de vergadering vijf maanden gunt. Zonder bijzondere omstandigheden is er geen uitstel. -/
theorem art2_58_kalender : let e := art2_10a_eindeBoekjaar 2025 none
    art2_58_termijnen e 0 false = (Datum.nr ⟨2026, 6, 30⟩, Datum.nr ⟨2026, 7, 31⟩) ∧ art2_58_termijnen e 5 true = (Datum.nr ⟨2026, 10, 31⟩, Datum.nr ⟨2026, 11, 30⟩) ∧
    art2_58_termijnen e 4 false = art2_58_termijnen e 0 false := by decide +kernel

/-- **Weigert een bestuurder te tekenen, dan moet erbij staan waarom.** Een middelgrote coöperatie kan niet zonder bestuursverslag en overige gegevens, een kleine wel, en een groepsmaatschappij met de vrijstelling van
art. 2:403 ook. Zonder raad en zonder accountant is een kascommissie nodig, en wie de cijfers goedkeurt, scheldt niemand iets kwijt. -/
theorem art2_58_stukken : let s : Ledenjaarstukken := { ondertekendDoorAllen := true, overigeGegevens := [.accountantsverklaring] }
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := false } .klein = false ∧
    Ledenjaarstukken.voldoen { ondertekendDoorAllen := false, redenOntbrekendGemeld := true, metBestuursverslag := false } .klein = true ∧
    s.voldoen .middelgroot = true ∧ ({ s with overigeGegevens := [] } : Ledenjaarstukken).voldoen .middelgroot = false ∧ ({ s with metBestuursverslag := false } : Ledenjaarstukken).voldoen .middelgroot = false ∧
    ({ s with metBestuursverslag := false, overigeGegevens := [], groepsvrijstelling := true, doenZichVoor := [.winstbestemming] } : Ledenjaarstukken).voldoen .middelgroot = true ∧
    ({ s with vanafOproepMetGratisAfschrift := false } : Ledenjaarstukken).voldoen .klein = false ∧ art2_58_kascommissieNodig false none = true ∧ art2_58_kascommissieNodig true none = false ∧
    art2_58_vaststelling .algemeneVergadering false = (true, false) ∧ art2_58_vaststelling .bestuur false = (false, false) ∧ art2_58_ontheffing true false = false := by decide

/-- **Een W.A.-coöperatie hoeft niets te melden over de bijdrage in een tekort, een B.A.-coöperatie wel**, en een nevenvestiging mag niet ongenoemd blijven. -/
theorem art2_58_lid3_voordoen : let s : Ledenjaarstukken := { ondertekendDoorAllen := true, overigeGegevens := [.accountantsverklaring] }
    s.voldoen .groot = true ∧ ({ s with doenZichVoor := [.bijdrageInTekort] } : Ledenjaarstukken).voldoen .groot = false ∧ ({ s with doenZichVoor := [.nevenvestigingen] } : Ledenjaarstukken).voldoen .groot = false ∧
    ({ s with doenZichVoor := [.bijdrageInTekort], overigeGegevens := [.accountantsverklaring, .bijdrageInTekort] } : Ledenjaarstukken).voldoen .groot = true := by decide

/-- **Een bestuursverslag dat pas in juli klaar is, komt te laat, ook als de jaarrekening er op 30 juni lag.** Een kleine coöperatie heeft er geen nodig. De vergadering is uiterlijk 31 juli. -/
theorem art2_58_lid1_verslagTeLaat : let e := Datum.nr ⟨2025, 12, 31⟩; let j : Ledenjaarrekening := { terInzage := some (Datum.nr ⟨2026, 6, 30⟩), bestuursverslag := some (Datum.nr ⟨2026, 7, 1⟩), vergadering := some (Datum.nr ⟨2026, 7, 31⟩) }
    art2_58_lid1_opTijd j .groot false e 0 false = (false, true) ∧ art2_58_lid1_opTijd j .klein false e 0 false = (true, true) ∧ art2_58_lid1_opTijd j .groot true e 0 false = (true, true) ∧
    art2_58_lid1_opTijd { j with bestuursverslag := none } .groot false e 0 false = (false, true) ∧
    art2_58_lid1_opTijd { j with bestuursverslag := j.terInzage } .groot false e 0 false = (true, true) ∧ art2_58_lid1_opTijd { j with vergadering := some (Datum.nr ⟨2026, 8, 1⟩) } .klein false e 0 false = (true, false) ∧
    art2_58_lid1_opTijd { terInzage := none } .klein false e 0 false = (false, false) ∧ art2_58_lid1_opTijd { terInzage := some (Datum.nr ⟨2026, 7, 1⟩) } .klein false e 0 false = (false, false) := by decide +kernel

/-! ## Overeenkomsten met de leden en uittreden (art. 2:59 en 2:60) -/

/-- Een wijziging door de coöperatie van een overeenkomst met haar leden. -/
@[artikel "2:59" 1, artikel "2:59" 2]
structure Wijzigingsbesluit where
  /-- De overeenkomst hoort bij het bedrijf van de coöperatie, zoals een leveringscontract. -/
  inUitoefeningBedrijf : Bool := true
  /-- De bevoegdheid is "in de overeenkomst op duidelijke wijze" voorbehouden. -/
  duidelijkInOvereenkomst : Bool := false
  /-- De overeenkomst verwijst alleen naar "statuten, reglementen, algemene voorwaarden of dergelijke". -/
  alleenVerwijzing : Bool := false
  schriftelijkMeegedeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:59 lid 1 en 2: dit artikel houdt de wijziging tegen: de rechtspersoon had haar niet duidelijk in de overeenkomst voorbehouden, of deelde haar niet schriftelijk mee. Buiten "de uitoefening van haar bedrijf"
zegt het artikel niets. Dan beslist het gewone contractenrecht, en `false` betekent dus niet dat zij mag wijzigen. -/
@[artikel "2:59" 1, artikel "2:59" 2]
def Wijzigingsbesluit.stuitOpArt59 (w : Wijzigingsbesluit) : Bool :=
  w.inUitoefeningBedrijf && !(w.duidelijkInOvereenkomst && !w.alleenVerwijzing && w.schriftelijkMeegedeeld)

/-- **Een meerderheid in de ledenvergadering kan de melkprijs in lopende contracten niet verlagen**, ook niet als het contract naar het reglement verwijst. Staat het voorbehoud
duidelijk in het contract, dan moet het lid de wijziging nog op papier krijgen. Over de huur van een woning die de coöperatie buiten haar bedrijf aan een lid verhuurt, gaat het artikel niet. -/
theorem art2_59_melkprijs : Wijzigingsbesluit.stuitOpArt59 { alleenVerwijzing := true, duidelijkInOvereenkomst := true } = true ∧ Wijzigingsbesluit.stuitOpArt59 {} = true ∧
    Wijzigingsbesluit.stuitOpArt59 { duidelijkInOvereenkomst := true, schriftelijkMeegedeeld := false } = true ∧ Wijzigingsbesluit.stuitOpArt59 { duidelijkInOvereenkomst := true } = false ∧
    Wijzigingsbesluit.stuitOpArt59 { inUitoefeningBedrijf := false } = false := by decide

/-- Art. 2:60: wat er overblijft van een voorwaarde aan uittreding uit een coöperatie; `none`: dit artikel geldt niet, want het gaat alleen over "de coöperatie". De voorwaarde is een getal, zoals een uittreegeld in
euro's of een opzegtermijn in maanden. `geoorloofd`: wat past bij doel en strekking van de coöperatie en de vrijheid van uittreding in stand laat (oordeel). Wat verder gaat, is "in zoverre voor niet geschreven". -/
@[artikel "2:60"]
def art2_60_uittreevoorwaarde (r : Rechtsvorm) (inStatuten : Bool) (bedongen geoorloofd : Nat) : Option Nat :=
  if r == .cooperatie then some (if inStatuten then min bedongen geoorloofd else 0) else none

/-- **Een te hoog uittreegeld wordt lager, maar verdwijnt niet.** Alleen als de statuten zwijgen, is het nul. Voor een onderlinge geldt dit artikel niet. -/
theorem art2_60_matigen (b g : Nat) : (g < b → art2_60_uittreevoorwaarde .cooperatie true b g = some g) ∧ (b ≤ g → art2_60_uittreevoorwaarde .cooperatie true b g = some b) ∧
    art2_60_uittreevoorwaarde .cooperatie false b g = some 0 ∧ art2_60_uittreevoorwaarde .onderlingeWaarborgmaatschappij true b g = none := by
  simp [art2_60_uittreevoorwaarde]; omega

/-! ## Als de leden kunnen moeten bijbetalen (art. 2:61) -/

/-- Art. 2:61, aanhef: de strengere regels gelden voor de coöperatie die niet elke bijdrageplicht uitsloot. -/
@[artikel "2:61"]
def art2_61_geldt (r : Rechtsvorm) (b : Bijdrageregeling) : Bool := r == .cooperatie && b != .uitgesloten

/-- Art. 2:61 onder a: het lid kan zijn lidmaatschap ook zonder schriftelijke aanvraag en toelating bewijzen. Aanvraag, antwoord en lidnummer zijn wel voorgeschreven. Uitkomst:
(procedure gevolgd, of er is geen voorgeschreven; bewijs van lidmaatschap mogelijk). -/
@[artikel "2:61"]
def art2_61_a_toelating (r : Rechtsvorm) (b : Bijdrageregeling) (schriftelijkAangevraagd schriftelijkBericht nummerMeegedeeld toegelaten : Bool) : Bool × Bool :=
  (!art2_61_geldt r b || (schriftelijkAangevraagd && schriftelijkBericht && (!toegelaten || nummerMeegedeeld)), toegelaten)

/-- Art. 2:61 onder b: het bestuur moet de aanvraag op deze dag nog hebben: ten minste tien jaar, behalve als het lidmaatschap blijkt uit een ondertekende en gedagtekende
verklaring in de administratie. -/
@[artikel "2:61"]
def art2_61_b_bewaren (r : Rechtsvorm) (b : Bijdrageregeling) (aangevraagd : Dag) (verklaringInAdministratie : Bool) (op : Dag) : Bool :=
  art2_61_geldt r b && !verklaringInAdministratie && decide (aangevraagd ≤ op ∧ op ≤ Kalender.jarenLater aangevraagd 10)

/-- Hoe een lid opzegt. -/
@[artikel "2:61"]
inductive Ledenopzegging where
  /-- "bij een afzonderlijk geschrift" -/
  | afzonderlijkGeschrift
  /-- Een ondertekende, gedagtekende verklaring in de administratie. -/
  | verklaringInAdministratie
  /-- Bijvoorbeeld mondeling, of in een brief over iets anders. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:61 onder c: (de vorm is goed; het lid mag de opzegging op kosten van de coöperatie bij deurwaardersexploot herhalen, als het bestuur haar niet binnen veertien dagen schriftelijk erkende). Geldt art. 2:61 niet, dan is de
opzegging vormvrij en is er geen herhaling op kosten van de coöperatie. De veertien dagen lopen volgens de Algemene termijnenwet. -/
@[artikel "2:61"]
def Ledenopzegging.gevolg (o : Ledenopzegging) (r : Rechtsvorm) (b : Bijdrageregeling) (opgezegd : Dag) (erkend : Option Dag) (vandaag : Dag) : Bool × Bool :=
  let goed := o != .anders
  (!art2_61_geldt r b || goed,
    art2_61_geldt r b && goed && !binnenTermijn opgezegd (.dagen 14) erkend && (AlgemeneTermijnenwet.einddag opgezegd (.dagen 14)).any (· < vandaag))

/-- Hoe het bestuur de ledenlijst bij het handelsregister bijwerkt (art. 2:61 onder d). -/
@[artikel "2:61"]
inductive Ledenlijstwijziging where
  /-- "een schriftelijke opgave van de wijzigingen" -/
  | opgave
  | nieuweLijst
  deriving DecidableEq, Repr

/-- Art. 2:61 onder d: de ledenlijst bij het handelsregister is in orde. Bij de inschrijving is "Een door het bestuur gewaarmerkt afschrift" neergelegd, en "Binnen een maand na het einde van ieder boekjaar" volgde een opgave van de
wijzigingen "die de ledenlijst in de loop van het boekjaar heeft ondergaan" óf, als de Kamer van Koophandel dat nodig vindt, een nieuwe lijst. Veranderde er niets (`gewijzigd`), dan valt er niets op te geven. -/
@[artikel "2:61"]
def art2_61_d_ledenlijst (r : Rechtsvorm) (b : Bijdrageregeling) (bijInschrijvingNeergelegd gewaarmerkt gewijzigd kamerWilNieuweLijst : Bool) (eindeBoekjaar : Dag) (bijgewerkt : Option (Dag × Ledenlijstwijziging)) : Bool :=
  !art2_61_geldt r b || (bijInschrijvingNeergelegd && gewaarmerkt &&
    ((!gewijzigd && !kamerWilNieuweLijst) || bijgewerkt.any fun (d, w) => decide (eindeBoekjaar < d ∧ d ≤ uiterlijkNaAfloop eindeBoekjaar 1) && w == if kamerWilNieuweLijst then .nieuweLijst else .opgave))

/-- **Hoe meer een lid kan verliezen, hoe zorgvuldiger de papieren.** Een U.A.-coöperatie hoeft geen ledenlijst te deponeren en geen aanvragen te bewaren, en haar leden kunnen mondeling opzeggen; bij een B.A.-coöperatie is dat anders.
Een onderlinge valt er buiten. -/
theorem art2_61_wie (m : Nat) (d : Dag) : art2_61_geldt .cooperatie .uitgesloten = false ∧ art2_61_geldt .cooperatie (.beperkt m) = true ∧ art2_61_geldt .cooperatie .wettelijk = true ∧
    art2_61_geldt .onderlingeWaarborgmaatschappij .wettelijk = false ∧
    art2_61_d_ledenlijst .cooperatie .uitgesloten false false true false d none = true ∧ art2_61_d_ledenlijst .cooperatie (.beperkt m) false false true false d none = false ∧
    Ledenopzegging.anders.gevolg .cooperatie .uitgesloten d none (d + 60) = (true, false) ∧ (Ledenopzegging.anders.gevolg .cooperatie (.beperkt m) d none (d + 60)).1 = false ∧
    art2_61_a_toelating .cooperatie .uitgesloten false false false true = (true, true) ∧ art2_61_b_bewaren .cooperatie .uitgesloten d false d = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Mondeling opzeggen telt niet, en wie geen ontvangstbevestiging krijgt, stuurt na twee weken de deurwaarder.** Een ontbrekend formulier maakt iemand niet minder lid. -/
theorem art2_61_papieren : let d := Datum.nr ⟨2026, 9, 1⟩; let v (o : Ledenopzegging) := o.gevolg .cooperatie .wettelijk d
    let a := art2_61_a_toelating .cooperatie .wettelijk; let w := art2_61_b_bewaren .cooperatie .wettelijk d
    v .anders none (d + 30) = (false, false) ∧ v .afzonderlijkGeschrift none (d + 15) = (true, true) ∧ v .afzonderlijkGeschrift none (d + 14) = (true, false) ∧
    v .verklaringInAdministratie (some (d + 14)) (d + 30) = (true, false) ∧
    a false false false true = (false, true) ∧ a true true false true = (false, true) ∧ a true true false false = (true, false) ∧
    w false (Datum.nr ⟨2036, 9, 1⟩) = true ∧ w false (Datum.nr ⟨2036, 9, 2⟩) = false ∧ w true d = false := by decide +kernel

/-- **De ledenlijst over 2025 moet uiterlijk maandag 2 februari 2026 zijn bijgewerkt**, omdat 31 januari een zaterdag is; na een boekjaar tot en met 30 juni 2026 is dat vrijdag 31 juli. Wil de Kamer van Koophandel een nieuwe lijst, dan
komt die in de plaats van de opgave en geldt dezelfde termijn. Een afschrift zonder waarmerk telt niet. Bleef de ledenlijst
het hele jaar gelijk, dan hoeft er niets, tenzij de Kamer een nieuwe lijst wil. -/
theorem art2_61_d_bijwerken : let e := art2_10a_eindeBoekjaar 2025 none; let l := art2_61_d_ledenlijst .cooperatie .wettelijk; let feb (n : Nat) := Datum.nr ⟨2026, 2, n⟩; let juni := Datum.nr ⟨2026, 6, 30⟩
    l true true true false e (some (feb 2, .opgave)) = true ∧ l true true true false e (some (feb 3, .opgave)) = false ∧ l true true true true e (some (feb 2, .nieuweLijst)) = true ∧
    l true true true true e (some (feb 3, .nieuweLijst)) = false ∧ l true true true true e (some (feb 2, .opgave)) = false ∧ l true false true false e (some (feb 2, .opgave)) = false ∧ l false true true false e (some (feb 2, .opgave)) = false ∧
    l true true true false e none = false ∧ l true true true false e (some (e, .opgave)) = false ∧
    l true true true false juni (some (Datum.nr ⟨2026, 7, 31⟩, .opgave)) = true ∧ l true true true false juni (some (Datum.nr ⟨2026, 8, 3⟩, .opgave)) = false ∧
    l true true false false e none = true ∧ l true true false true e none = false ∧ l true true false true e (some (feb 2, .nieuweLijst)) = true ∧ l false true false false e none = false := by decide +kernel

/-! ## De onderlinge waarborgmaatschappij (art. 2:62) -/

/-- Iemand met een of meer verzekeringen bij een onderlinge. -/
@[artikel "2:62"]
structure Verzekerde where
  /-- Het aantal lopende overeenkomsten waarbij hij verzekeringnemer is en waaruit lidmaatschap voortvloeit, tenzij hij zelf geen lid is: zelf gesloten, of met het lidmaatschap overgenomen. -/
  lopend : Nat
  /-- Het aantal lopende overeenkomsten die hij overnam terwijl het lidmaatschap volgens de statuten niet meeging. -/
  zonderLidmaatschap : Nat := 0
  /-- De onderlinge mag ook niet-leden verzekeren en laat deze verzekerde buiten het lidmaatschap. -/
  alsNietLid : Bool := false
  /-- Was hij lid en bepalen de statuten iets anders over het einde: is zijn lidmaatschap volgens die bepaling geëindigd? Dat kan eerder zijn dan het einde van de laatste overeenkomst, of later. `none`: zo'n bepaling is er niet. -/
  geeindigdVolgensStatuten : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:62 onder a en b: hij is van rechtswege lid zolang er een verzekering loopt, behalve waar de statuten het anders regelen. -/
@[artikel "2:62"]
def Verzekerde.lid (v : Verzekerde) (statutenLatenNietLedenToe : Bool) : Bool :=
  !(v.alsNietLid && statutenLatenNietLedenToe) && v.geeindigdVolgensStatuten.elim (decide (0 < v.lopend)) (!·)

/-- Art. 2:62 onder b, tweede zin: gaan er verzekeringen over op een ander, dan gaat het lidmaatschap mee "voor zover uit die overeenkomst voortvloeiende", en "behoudens afwijkende bepalingen in de statuten". `met` en `zonder`: hoeveel overeenkomsten overgaan
uit `lopend` en uit `zonderLidmaatschap`. Is de oude geen lid, bijvoorbeeld omdat de onderlinge ook niet-leden mag verzekeren, dan is er geen lidmaatschap dat mee kan gaan. Uitkomst: de oude en de nieuwe verzekerde. -/
@[artikel "2:62"]
def Verzekerde.draagtOver (oud nieuw : Verzekerde) (met zonder : Nat) (statutenSluitenOvergangUit statutenLatenNietLedenToe : Bool) : Verzekerde × Verzekerde :=
  let m := min met oud.lopend
  let z := min zonder oud.zonderLidmaatschap
  ({ oud with lopend := oud.lopend - m, zonderLidmaatschap := oud.zonderLidmaatschap - z },
    if oud.lid statutenLatenNietLedenToe && !statutenSluitenOvergangUit then { nieuw with lopend := nieuw.lopend + m, zonderLidmaatschap := nieuw.zonderLidmaatschap + z }
    else { nieuw with zonderLidmaatschap := nieuw.zonderLidmaatschap + z + m })

/-- **Wie een verzekering sluit bij een onderlinge, wordt vanzelf lid, en blijft dat tot de laatste polis eindigt.** De statuten kunnen het lidmaatschap eerder of later laten eindigen. -/
theorem art2_62_polis (n : Nat) : Verzekerde.lid { lopend := n + 1 } false = true ∧ Verzekerde.lid { lopend := 0 } false = false ∧
    Verzekerde.lid { lopend := n + 1, alsNietLid := true } false = true ∧ Verzekerde.lid { lopend := n + 1, alsNietLid := true } true = false ∧
    Verzekerde.lid { lopend := 1, geeindigdVolgensStatuten := some true } false = false ∧ Verzekerde.lid { lopend := 0, geeindigdVolgensStatuten := some false } false = true := by
  simp [Verzekerde.lid]

/-- **Neemt de koper van een boerderij de polis over, dan wordt hij lid, tenzij de statuten die overgang uitsluiten.** Heeft hij al een eigen polis, dan is hij het toch. Verkoopt hij de overgenomen polis door en houdt hij zijn eigen, dan blijft hij lid; doet hij
zijn eigen polis weg, dan niet. Van een verzekerde die geen lid was, krijgt hij ook geen lidmaatschap. -/
theorem art2_62_overgang : let boer : Verzekerde := { lopend := 1 }; let niemand : Verzekerde := { lopend := 0 }; let koper : Verzekerde := { lopend := 1, zonderLidmaatschap := 1 }
    let nietLid : Verzekerde := { boer with alsNietLid := true }
    boer.draagtOver niemand 1 0 false false = (niemand, boer) ∧ (boer.draagtOver niemand 1 0 true false).2.lid false = false ∧ boer.draagtOver boer 1 0 true false = (niemand, koper) ∧ koper.lid false = true ∧
    (koper.draagtOver niemand 0 1 true false).1.lid false = true ∧ (koper.draagtOver niemand 1 0 true false).1.lid false = false ∧ (koper.draagtOver niemand 0 1 false false).2.lid false = false ∧
    koper.draagtOver koper 5 5 false false = ({ lopend := 0 }, { lopend := 2, zonderLidmaatschap := 2 }) ∧
    (nietLid.draagtOver niemand 1 0 false true).2.lid true = false ∧ (nietLid.draagtOver niemand 1 0 false false).2.lid false = true ∧ (boer.draagtOver niemand 1 0 false true).2.lid true = true := by decide

/-- Art. 2:62 onder c: deze bepaling over aandelen in een nv geldt ook als het waarborgkapitaal van een onderlinge in aandelen is verdeeld. `letter`: het toevoegsel van het
artikelnummer; "79-89" en "90-92" omvatten ook de artikelen met een letter daartussen, dus tot en met 2:89 en 2:92 zelf. -/
@[artikel "2:62"]
def art2_62_c_geldt (waarborgkapitaalInAandelen : Bool) (nummer : Nat) (letter : String) (lid : Nat) : Bool :=
  waarborgkapitaalInAandelen && (decide (79 ≤ nummer ∧ nummer ≤ 88) || (nummer == 89 && letter == "") || decide (90 ≤ nummer ∧ nummer ≤ 91) || (nummer == 92 && letter == "") ||
    (nummer == 95 && letter == "") || (nummer == 96 && letter == "" && lid == 1) || (nummer == 98 && letter == "" && (lid == 1 || lid == 6)) ||
    (nummer == 98 && letter == "c" && (lid == 1 || lid == 2)))

/-- **De onderlinge mag geen niet-volgestorte eigen aandelen verkrijgen, maar de vermogenstoets van art. 2:98 lid 2 geldt voor haar niet.** Het verbod om eigen aandelen te nemen
(art. 2:95) geldt wel, de uitkoop van art. 2:92a niet. -/
theorem art2_62_c_grenzen : art2_62_c_geldt true 98 "" 1 = true ∧ art2_62_c_geldt true 98 "" 2 = false ∧ art2_62_c_geldt true 95 "" 2 = true ∧ art2_62_c_geldt true 92 "a" 1 = false ∧
    art2_62_c_geldt true 86 "c" 1 = true ∧ art2_62_c_geldt true 89 "a" 1 = false ∧ art2_62_c_geldt true 96 "" 2 = false ∧ art2_62_c_geldt true 98 "c" 3 = false ∧
    art2_62_c_geldt true 78 "a" 1 = false ∧ art2_62_c_geldt true 91 "a" 1 = true ∧ art2_62_c_geldt true 98 "c" 2 = true ∧ art2_62_c_geldt true 96 "" 1 = true ∧
    art2_62_c_geldt true 98 "" 6 = true ∧ art2_62_c_geldt true 79 "" 1 = true ∧ art2_62_c_geldt false 79 "" 1 = false := by decide

/-! ## Beschermde woorden (art. 2:63) -/

/-- Art. 2:63 lid 1: verboden gebruik van een beschermd woord bij het doen van zaken. -/
@[artikel "2:63" 1]
def art2_63_verboden (r : Rechtsvorm) (gebruikt : Ledennaam) (doetZaken : Bool) : Bool :=
  !([Rechtsvorm.cooperatie, .onderlingeWaarborgmaatschappij].contains r) && doetZaken && (gebruikt.cooperatief || gebruikt.onderling || gebruikt.wederkerig)

/-- Art. 2:63 lid 2: deze rechtspersoon kan een verbod met dwangsom vorderen. -/
@[artikel "2:63" 2]
def art2_63_lid2_kanVorderen (eiser overtreder : Rechtsvorm) (gebruikt : Ledennaam) (doetZaken : Bool) : Bool :=
  [Rechtsvorm.cooperatie, .onderlingeWaarborgmaatschappij].contains eiser && art2_63_verboden overtreder gebruikt doetZaken

/-- **Een bv mag zich niet coöperatief noemen, en elke coöperatie kan daartegen optreden**, ook als zij geen concurrent is. Een onderlinge mag het woord volgens dit artikel wel
gebruiken. Een vereniging die geen zaken doet, overtreedt niets. -/
theorem art2_63_woorden : art2_63_lid2_kanVorderen .cooperatie .beslotenVennootschap { cooperatief := true } true = true ∧
    art2_63_lid2_kanVorderen .beslotenVennootschap .beslotenVennootschap { cooperatief := true } true = false ∧
    art2_63_verboden .onderlingeWaarborgmaatschappij { cooperatief := true } true = false ∧ art2_63_verboden .vereniging { onderling := true } false = false ∧
    art2_63_verboden .vereniging { wederkerig := true } true = true ∧ art2_63_verboden .vereniging { onderling := true } true = true ∧ art2_63_verboden .stichting {} true = false := by decide

/-! ## Grenzen -/

/-- **Verenigingsregels gelden niet voor een bv, en een stichting kan geen coöperatienaam hebben die klopt.** -/
theorem art2_53a_en_54_andereVormen (t : Bool) (b : Verenigingsbepaling) (n : Ledennaam) (r : Bijdrageregeling) : b.geldt t .beslotenVennootschap = false ∧ n.voldoet .stichting r = false := by
  cases b <;> simp [Verenigingsbepaling.geldt, Ledennaam.voldoet]

/-- **Zwijgen de statuten over de maatstaf, dan telt ieder voor één**, ook naast een lid dat veel meer leverde. -/
theorem art2_55_gelijk (d : Dag) : art2_55_omslag { ontbonden := d } 900 [{ maatstaf := 5 }, { maatstaf := 1 }] = [450, 450] := by
  simp [art2_55_omslag, Tekortlid.aansprakelijk, omslagronden, Omslagdeel.draagBij, Bijdrageregeling.grens]

/-- **De bewaarplicht begint op de dag van de aanvraag, en de herhaling per deurwaarder kan als de erkenning op dag vijftien komt.** -/
theorem art2_61_eersteDag : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_61_b_bewaren .cooperatie .wettelijk d false d = true ∧ Ledenopzegging.afzonderlijkGeschrift.gevolg .cooperatie .wettelijk d (some (d + 15)) (d + 16) = (true, true) := by decide +kernel

/-- **Niemand draagt meer polissen over dan hij heeft.** -/
theorem art2_62_nietMeer (o n : Verzekerde) (m z : Nat) (s t : Bool) : let (o', n') := o.draagtOver n m z s t
    o'.lopend + o'.zonderLidmaatschap + n'.lopend + n'.zonderLidmaatschap = o.lopend + o.zonderLidmaatschap + n.lopend + n.zonderLidmaatschap := by
  simp only [Verzekerde.draagtOver]; split <;> simp only <;> omega

/-- **Van art. 2:79 tot en met 2:92 valt alleen 2:89a buiten de verwijzing**, en daarna 2:92a en 2:92b. De andere artikelen met een letter, zoals 2:87a en 2:91a, vallen erin. -/
theorem art2_62_c_reeks (n lid : Nat) (letter : String) : (79 ≤ n → n ≤ 88 → art2_62_c_geldt true n letter lid = true) ∧ (90 ≤ n → n ≤ 91 → art2_62_c_geldt true n letter lid = true) ∧
    art2_62_c_geldt true 89 "" lid = true ∧ art2_62_c_geldt true 92 "" lid = true ∧ art2_62_c_geldt true 89 "a" 1 = false ∧ art2_62_c_geldt true 92 "a" 1 = false ∧ art2_62_c_geldt true 92 "b" 1 = false ∧
    art2_62_c_geldt true 93 "" 1 = false ∧ art2_62_c_geldt true 98 "c" 1 = true := by
  refine ⟨fun h1 h2 => by simp [art2_62_c_geldt, h1, h2], fun h1 h2 => by simp [art2_62_c_geldt, h1, h2], by simp [art2_62_c_geldt], by simp [art2_62_c_geldt], by decide, by decide, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
