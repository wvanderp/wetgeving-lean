import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Aanvaarding

/-!
# Burgerlijk Wetboek Boek 4, titel 6, afdeling 4: verdeling van de nalatenschap (art. 4:227–4:233)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Verdelen gaat volgens Boek 3, titel 7. Daar komen de toerekening van schulden aan de erflater en de inbreng van giften bij.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Schulden toerekenen (art. 4:227 en 4:228) -/

/-- Art. 4:227: gelden de gewone regels voor verdeling ook voor een nalatenschap? Zij is een bijzondere gemeenschap van titel 7. -/
@[artikel "4:227"]
def art4_227_titel7 : Bool := Gemeenschapssoort.nalatenschap.bijzonder

/-- Een schuld van een erfgenaam bij de verdeling (art. 4:228). -/
@[artikel "4:228" 1, artikel "4:228" 2]
inductive Toerekenbareschuld where
  /-- Lid 1: wat hij aan de erflater schuldig bleef. -/
  | aanErflater
  /-- Lid 2: een schuld uit een wettelijk recht, legitieme of legaat (art. 4:7 lid 1 onder f–h) aan een mede-erfgenaam. -/
  | aanMedeErfgenaam (soort : Nalatenschapsschuld) (opeisbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:228: kan een mede-erfgenaam verlangen dat zij op het aandeel van de schuldenaar wordt toegerekend? -/
@[artikel "4:228" 1, artikel "4:228" 2]
def Toerekenbareschuld.toerekenen (verlangd : Bool) : Toerekenbareschuld → Bool
  | .aanErflater => verlangd
  | .aanMedeErfgenaam s opeisbaar => verlangd && opeisbaar && [Nalatenschapsschuld.wettelijkeRechten, .legitieme, .legaat, .legaatNatuurlijk].contains s

/-- **Wie van moeder leende, krijgt minder uit de erfenis**, met precies de rekenwijze van art. 3:184: drie erfgenamen, een boedel van € 90.000 en een lening van € 30.000. Een legaat dat nog niet opeisbaar is, wacht. -/
theorem art4_228_lening : art4_227_titel7 = true ∧ Toerekenbareschuld.aanErflater.toerekenen true = true ∧ voorbeeldBoedel.naToerekening 90000 30000 { naam := "A" } = 10000 ∧
    (Toerekenbareschuld.aanMedeErfgenaam .legaat false).toerekenen true = false ∧ (Toerekenbareschuld.aanMedeErfgenaam .legaat true).toerekenen true = true ∧ (Toerekenbareschuld.aanMedeErfgenaam .giftAlsLegaat true).toerekenen true = false := by decide

/-! ## Inbreng (art. 4:229–4:233) -/

/-- Een gift die misschien moet worden ingebracht (art. 4:229, 4:231 en 4:233 lid 1). -/
@[artikel "4:229" 1, artikel "4:229" 2, artikel "4:231", artikel "4:233" 1]
structure Inbrenggift where
  gift : Gift
  /-- Voorgeschreven bij de gift. -/
  bijGift : Bool := false
  /-- Wat de uiterste wil erover zegt: `some true` schrijft inbreng voor, `some false` maakt haar ongedaan. -/
  uitersteWil : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 4:229: moet zij worden ingebracht? Alleen als de erflater dat voorschreef; de uiterste wil heeft het laatste woord. Een gift aan de echtgenoot zonder verrijking telt niet (art. 4:68). -/
@[artikel "4:229" 1, artikel "4:229" 2, artikel "4:233" 1]
def Inbrenggift.verplicht (g : Inbrenggift) : Bool := g.uitersteWil.getD g.bijGift && decide (0 < g.gift.vorm.waarde - g.gift.zonderVerrijking)

/-- **Kreeg je zus bij leven een ton, dan telt dat bij de verdeling alleen mee als vader dat heeft gezegd**; voor de legitieme telt het altijd (art. 4:67 onder d). In zijn testament kan hij zich bedenken. -/
theorem art4_229_zus (o : Dag) : let g : Gift := { vorm := .gewoon 100000, prestatie := 0, aanLegitimaireTak := true }
    ({ gift := g } : Inbrenggift).verplicht = false ∧ ({ gift := g, bijGift := true } : Inbrenggift).verplicht = true ∧ ({ gift := g, bijGift := true, uitersteWil := some false } : Inbrenggift).verplicht = false ∧ g.inAanmerking o = true := by
  simp [Inbrenggift.verplicht, Gift.inAanmerking, Giftvorm.waarde]

/-- Art. 4:230: wat wie bij plaatsvervulling erft moet inbrengen: zijn eigen giften en, naar zijn erfdeel, die aan wie hij vervangt. -/
@[artikel "4:230"]
def art4_230_inbreng (eigen aanVervangene deel deelStaak : Nat) : Nat := eigen + aanVervangene * deel / deelStaak

/-- **Kleinkinderen brengen samen in wat hun overleden vader had moeten inbrengen.** -/
theorem art4_230_kleinkinderen : art4_230_inbreng 0 60000 1 2 + art4_230_inbreng 0 60000 1 2 = 60000 ∧ art4_230_inbreng 5000 60000 1 2 = 35000 := by decide

/-- Art. 4:231: welk deel van de gift voor inbreng telt als de begiftigde in gemeenschap is getrouwd: de hele gift, tenzij de erflater anders bepaalde (`deelVolgensErflater`). -/
@[artikel "4:231"]
def art4_231_deel (waarde : Nat) (_inGemeenschapGehuwd : Bool) (deelVolgensErflater : Option Nat) : Nat := deelVolgensErflater.getD waarde

/-- **"De helft was voor mijn man" helpt niet**: de dochter brengt de hele gift in. -/
theorem art4_231_helft (w : Nat) (g : Bool) : art4_231_deel w g none = w ∧ art4_231_deel w g (some (w / 2)) = w / 2 := ⟨rfl, rfl⟩

/-- Art. 4:233 lid 1: de waarde van de gift met zes procent enkelvoudige rente per jaar sinds het openvallen, naar dagen. -/
@[artikel "4:233" 1]
def art4_233_metRente (waarde dagenSindsOpenvallen : Nat) : Nat := waarde + waarde * 6 * dagenSindsOpenvallen / 36500

/-- Art. 4:233: wat elke erfgenaam uit de boedel krijgt: zijn aandeel in de boedel vermeerderd met alle inbreng, min wat hij zelf inbrengt. Is zijn inbreng groter dan zijn aandeel, dan hoeft hij niets bij te betalen (lid 2); hij valt dan weg uit de verdeling en de anderen delen de boedel met hun eigen inbreng. `erfgenamen`: gewicht en in te brengen bedrag. -/
@[artikel "4:233" 1, artikel "4:233" 2]
def inbrengverdeling (boedel : Nat) (erfgenamen : List (Nat × Nat)) : List Nat :=
  ronde erfgenamen.length (erfgenamen.map fun e => (e.1, e.2, true))
where
  /-- Eén ronde: wie te veel inbrengt, doet niet meer mee; daarna opnieuw. -/
  ronde : Nat → List (Nat × Nat × Bool) → List Nat
  | 0, es => es.map fun _ => 0
  | n + 1, es =>
    let mee := es.filter (·.2.2)
    let som := boedel + (mee.map (·.2.1)).sum
    let gewicht := (mee.map (·.1)).sum
    let aandeel (e : Nat × Nat × Bool) := som * e.1 / gewicht
    if mee.any fun e => decide (aandeel e < e.2.1) then ronde n (es.map fun e => (e.1, e.2.1, e.2.2 && decide (e.2.1 ≤ aandeel e)))
    else es.map fun e => if e.2.2 then aandeel e - e.2.1 else 0

/-- **Drie kinderen, een boedel van € 90.000 en een dochter die al € 30.000 kreeg**: zij krijgt er nog € 10.000 bij, de anderen ieder € 40.000. Dat is gelijk aan een onbetaalde lening van hetzelfde bedrag (art. 4:228). -/
theorem art4_233_dochter : inbrengverdeling 90000 [(1, 30000), (1, 0), (1, 0)] = [10000, 40000, 40000] ∧ (inbrengverdeling 90000 [(1, 30000), (1, 0), (1, 0)]).headD 0 = (voorbeeldBoedel.naToerekening 90000 30000 { naam := "A" }).toNat := by decide

/-- **Wie meer kreeg dan zijn deel, hoeft niets terug te geven maar krijgt ook niets meer.** Van een boedel van € 60.000 en een gift van € 120.000 krijgen de twee anderen ieder de helft. -/
theorem art4_233_teVeel : inbrengverdeling 60000 [(1, 120000), (1, 0), (1, 0)] = [0, 30000, 30000] ∧ inbrengverdeling 60000 [(1, 0), (1, 0), (1, 0)] = [20000, 20000, 20000] := by decide

/-- De rente loopt pas vanaf het openvallen, hoe oud de gift ook is: na een jaar is € 10.000 er € 10.600. -/
theorem art4_233_rente (w : Nat) : art4_233_metRente w 0 = w ∧ art4_233_metRente 10000 365 = 10600 := by simp [art4_233_metRente]

/-- Art. 4:232 lid 1: verandert inbreng iets tegenover schuldeisers? Nee: een erfgenaam blijft gebonden naar zijn erfdeel. -/
@[artikel "4:232" 1]
def art4_232_verbonden (schuld : Nat) (erfdelen _inbreng : List Nat) : List Nat := art4_182_verbondenVoor schuld erfdelen false

/-- Art. 4:232 lid 2: gaan recht op en plicht tot inbreng mee als het erfdeel overgaat? -/
@[artikel "4:232" 2]
def art4_232_gaatMee (erfdeelGaatOver : Bool) : Bool := erfdeelGaatOver

/-- **Wie door inbreng niets uit de boedel krijgt, moet vaders schulden toch voor zijn deel betalen** als hij zuiver aanvaardde. Koop je een erfdeel, dan koop je de inbreng mee. -/
theorem art4_232_schulden (i : List Nat) : (inbrengverdeling 60000 [(1, 120000), (1, 0), (1, 0)]).headD 1 = 0 ∧ art4_232_verbonden 9000 [1, 1, 1] i = [3000, 3000, 3000] ∧ art4_232_gaatMee true = true := by
  refine ⟨by decide, by simp [art4_232_verbonden, art4_182_verbondenVoor, evenredig], rfl⟩

/-- Art. 4:15 lid 3: de vorderingen van de kinderen als er bij de vaststelling inbreng is. Dezelfde berekening als bij een gewone verdeling, met de echtgenoot als een van de erfgenamen; ook die kan een gift moeten inbrengen (art. 4:229 lid 1). Per erfgenaam het gewicht en de inbreng. -/
@[artikel "4:15" 3]
def art4_15_lid3_vorderingen (saldo : Nat) (echtgenoot : Nat × Nat) (kinderen : List (Nat × Nat)) : List Nat := (inbrengverdeling saldo (echtgenoot :: kinderen)).tail

/-- **Zonder inbreng krijgt elk kind dezelfde vordering als bij art. 4:13.** -/
theorem art4_15_lid3_zonderInbreng (g s l e : Nat) (ks : List Nat) : art4_15_lid3_vorderingen (g - (s + l)) (e, 0) (ks.map (·, 0)) = (art4_13_verdeling g s l e ks).vorderingen := by
  have n0 (l : List Nat) : (l.map fun _ => 0).sum = 0 := by induction l <;> simp_all
  have fid (l : List Nat) : (l.map fun x => (x, 0, true)).filter (·.2.2) = l.map fun x => (x, 0, true) := List.filter_eq_self.2 (by simp)
  have g1 (l : List Nat) : ((l.map fun x => (x, 0, true)).map (·.1 : Nat × Nat × Bool → Nat)) = l := by simp [Function.comp_def]
  have a : (inbrengverdeling (g - (s + l)) ((e :: ks).map (·, 0))) = evenredig (g - (s + l)) (e :: ks) := by
    simp only [inbrengverdeling, List.length_map, List.length_cons, List.map_map, Function.comp_def, inbrengverdeling.ronde]
    rw [fid (e :: ks), g1 (e :: ks)]
    simp [evenredig, Function.comp_def, n0]
  simpa [art4_15_lid3_vorderingen, art4_13_verdeling] using congrArg List.tail a

/-- **Kreeg een kind al een gift die het moet inbrengen, dan wordt zijn vordering kleiner; kreeg moeder die, dan worden de vorderingen van de kinderen groter.** -/
theorem art4_15_lid3_inbreng : art4_15_lid3_vorderingen 300000 (1, 0) [(1, 30000), (1, 0)] = [80000, 110000] ∧ art4_15_lid3_vorderingen 300000 (1, 30000) [(1, 0), (1, 0)] = [110000, 110000] := by decide

/-- Wie in een latere ronde precies zijn aandeel al heeft, doet nog mee en krijgt nul; de laatste krijgt de hele boedel. -/
theorem art4_233_precies : inbrengverdeling 60000 [(1, 200000), (1, 60000), (1, 0)] = [0, 0, 60000] ∧ inbrengverdeling 60000 [(1, 200000), (1, 70000), (1, 0)] = [0, 0, 60000] ∧ inbrengverdeling 60000 [(1, 200000), (1, 20000), (1, 0)] = [0, 20000, 40000] := by decide

end Wetgeving.BurgerlijkWetboek
