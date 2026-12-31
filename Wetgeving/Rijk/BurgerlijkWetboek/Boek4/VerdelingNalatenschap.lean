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
  /-- Lid 1: wat hij aan de erflater schuldig bleef: de contante waarde, en of zij onder een nog niet vervulde opschortende voorwaarde staat (art. 3:184). -/
  | aanErflater (contant : Nat) (voorwaardelijk : Bool := false)
  /-- Lid 2: een schuld uit een wettelijk recht, legitieme of legaat (art. 4:7 lid 1 onder f–h) aan deze mede-erfgenaam; `opeisbaar`: het bedrag dat bij de verdeling opeisbaar is. -/
  | aanMedeErfgenaam (schuldeiser : String) (soort : Nalatenschapsschuld) (opeisbaar : Nat)
  deriving DecidableEq, Repr

/-- Aan wie het toegerekende bedrag ten goede komt. -/
@[artikel "4:228" 1, artikel "4:228" 2]
inductive Toerekeningsbaat where
  /-- Aan allen samen: het telt bij de te verdelen boedel (art. 3:184). -/
  | boedel
  | medeErfgenaam (naam : String)
  deriving DecidableEq, Repr

/-- Art. 4:228 met art. 3:184: welk bedrag op het aandeel van de schuldenaar wordt toegerekend, en ten behoeve van wie, als deze andere erfgenaam het verlangt. Bij lid 2 kan alleen de mede-erfgenaam die schuldeiser is dat verlangen, en het bedrag is voor hem. -/
@[artikel "4:228" 1, artikel "4:228" 2, artikel "4:227"]
def Toerekenbareschuld.toerekenen (verlangdDoor : Option String) : Toerekenbareschuld → Nat × Toerekeningsbaat
  | .aanErflater contant voorwaardelijk => (art3_184_toerekening verlangdDoor.isSome contant voorwaardelijk, .boedel)
  | .aanMedeErfgenaam wie s opeisbaar => (if verlangdDoor == some wie && [Nalatenschapsschuld.wettelijkeRechten, .legitieme, .legaat, .legaatNatuurlijk].contains s then opeisbaar else 0, .medeErfgenaam wie)

/-- **Wie van moeder leende, krijgt minder uit de erfenis**, met precies de rekenwijze van art. 3:184: drie erfgenamen, een boedel van € 90.000 en een lening van € 30.000. Vraagt niemand erom, dan gebeurt het niet. -/
theorem art4_228_lening (n : Nat) : art4_227_titel7 = true ∧ (Toerekenbareschuld.aanErflater 30000).toerekenen (some "B") = (30000, .boedel) ∧ voorbeeldBoedel.naToerekening 90000 30000 { naam := "A" } = 10000 ∧ ((Toerekenbareschuld.aanErflater n).toerekenen none).1 = 0 ∧
    ((Toerekenbareschuld.aanErflater n true).toerekenen (some "B")).1 = 0 := ⟨by decide, by decide, by decide, rfl, rfl⟩

/-- **Is Anna haar broer Bram een legaat schuldig, dan kan alleen Bram vragen het van haar deel af te halen**, en het geld is voor hem. Wat nog niet opeisbaar is, wacht. -/
theorem art4_228_legaat : let l (n : Nat) : Toerekenbareschuld := .aanMedeErfgenaam "Bram" .legaat n
    (l 10000).toerekenen (some "Bram") = (10000, .medeErfgenaam "Bram") ∧ ((l 10000).toerekenen (some "Cas")).1 = 0 ∧ ((l 10000).toerekenen none).1 = 0 ∧ ((l 0).toerekenen (some "Bram")).1 = 0 ∧
    ((Toerekenbareschuld.aanMedeErfgenaam "Bram" .giftAlsLegaat 10000).toerekenen (some "Bram")).1 = 0 ∧ ((Toerekenbareschuld.aanMedeErfgenaam "Bram" .legitieme 10000).toerekenen (some "Bram")).1 = 10000 ∧
    ((Toerekenbareschuld.aanMedeErfgenaam "Bram" .wettelijkeRechten 10000).toerekenen (some "Bram")).1 = 10000 := by decide

/-! ## Inbreng (art. 4:229–4:233) -/

/-- Wat de erflater over inbreng voorschreef (art. 4:229 lid 1). -/
@[artikel "4:229" 1]
inductive Inbrengvoorschrift where
  | geen
  | geheel
  /-- Tot dit bedrag. -/
  | tot (bedrag : Nat)
  deriving DecidableEq, Repr

/-- Hoeveel er van een gift met deze waarde moet worden ingebracht. -/
@[artikel "4:229" 1]
def Inbrengvoorschrift.bedrag (waarde : Nat) : Inbrengvoorschrift → Nat
  | .geen => 0
  | .geheel => waarde
  | .tot b => min waarde b

/-- Een gift die misschien moet worden ingebracht (art. 4:229, 4:231 en 4:233 lid 1). -/
@[artikel "4:229" 1, artikel "4:229" 2, artikel "4:231", artikel "4:233" 1]
structure Inbrenggift where
  gift : Gift
  /-- De begiftigde is erfgenaam; wie verwierp, brengt niets in. -/
  isErfgenaam : Bool := true
  /-- Tot welk bedrag inbreng bij de gift is voorgeschreven; `Inbrengvoorschrift.geheel` voor de hele gift. -/
  bijGift : Inbrengvoorschrift := .geen
  /-- Wat de uiterste wil erover zegt; `some .geen` maakt een bij de gift opgelegde verplichting ongedaan. -/
  uitersteWil : Option Inbrengvoorschrift := none
  deriving DecidableEq, Repr

/-- Art. 4:229 en 4:233 lid 1 met art. 4:66 en 4:68: de waarde die moet worden ingebracht, nog zonder rente: "voor zover" de erflater dat voorschreef; de uiterste wil heeft het laatste woord. Een gift aan de echtgenoot telt niet voor zover zij hem niet verrijkte. -/
@[artikel "4:229" 1, artikel "4:229" 2, artikel "4:233" 1]
def Inbrenggift.inTeBrengen (g : Inbrenggift) : Nat := if g.isErfgenaam then (g.uitersteWil.getD g.bijGift).bedrag (g.gift.vorm.waarde - g.gift.zonderVerrijking) else 0

/-- Moet er iets worden ingebracht? -/
@[artikel "4:229" 1]
def Inbrenggift.verplicht (g : Inbrenggift) : Bool := decide (0 < g.inTeBrengen)

/-- Art. 4:233 lid 1, slot, met art. 4:70 lid 3: een uitkering uit een sommenverzekering die de erflater ter nakoming van een natuurlijke verbintenis sloot, geldt voor de inbreng als gift; een pensioen niet. -/
@[artikel "4:233" 1]
def polisAlsInbrenggift (uitkering : Nat) (isPensioen : Bool) (voorschrift : Inbrengvoorschrift) (overleden : Dag) : Inbrenggift := { gift := { vorm := .gewoon (if isPensioen then 0 else uitkering), prestatie := overleden }, bijGift := voorschrift }

/-- De polis die vader uit plichtsgevoel voor zijn zoon afsloot, telt mee als hij inbreng voorschreef; een pensioen nooit. -/
theorem art4_233_polis (n : Nat) (v : Inbrengvoorschrift) (d : Dag) : (polisAlsInbrenggift n false .geheel d).inTeBrengen = n ∧ (polisAlsInbrenggift n true v d).inTeBrengen = 0 := by
  cases v <;> simp [polisAlsInbrenggift, Inbrenggift.inTeBrengen, Inbrengvoorschrift.bedrag, Giftvorm.waarde]

/-- **Kreeg je zus bij leven een ton, dan telt dat bij de verdeling alleen mee als vader dat heeft gezegd**; voor de legitieme telt het altijd (art. 4:67 onder d). In zijn testament kan hij zich bedenken. -/
theorem art4_229_zus (o : Dag) : let g : Gift := { vorm := .gewoon 100000, prestatie := 0, aanLegitimaireTak := true }
    ({ gift := g } : Inbrenggift).verplicht = false ∧ ({ gift := g, bijGift := .geheel } : Inbrenggift).inTeBrengen = 100000 ∧ ({ gift := g, bijGift := .tot 50000 } : Inbrenggift).inTeBrengen = 50000 ∧ ({ gift := g, bijGift := .geheel, uitersteWil := some .geen } : Inbrenggift).verplicht = false ∧
    ({ gift := g, uitersteWil := some .geheel } : Inbrenggift).verplicht = true ∧ ({ gift := g, bijGift := .geheel, isErfgenaam := false } : Inbrenggift).verplicht = false ∧ g.inAanmerking o = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [Gift.inAanmerking]⟩

/-- Art. 4:230: wat wie bij plaatsvervulling erft moet inbrengen: zijn eigen giften en, naar de mate van zijn erfdeel, wat degene wiens plaats hij inneemt "had moeten inbrengen, was hij erfgenaam geweest". -/
@[artikel "4:230"]
def art4_230_inbreng (eigen aanVervangene : List Inbrenggift) (deel deelStaak : Nat) : Nat :=
  (eigen.map (·.inTeBrengen)).sum + (aanVervangene.map fun g => { g with isErfgenaam := true }.inTeBrengen).sum * deel / deelStaak

/-- **Kleinkinderen brengen samen in wat hun overleden vader had moeten inbrengen**, en niet de giften aan hem zonder zo'n voorschrift. -/
theorem art4_230_kleinkinderen : let g (n : Nat) (v : Inbrengvoorschrift) : Inbrenggift := { gift := { vorm := .gewoon n, prestatie := 0 }, bijGift := v }
    let vader : Inbrenggift := { g 60000 .geheel with isErfgenaam := false }
    art4_230_inbreng [] [vader] 1 2 + art4_230_inbreng [] [vader] 1 2 = 60000 ∧ art4_230_inbreng [g 5000 .geheel] [vader] 1 2 = 35000 ∧ art4_230_inbreng [g 5000 .geen] [g 60000 .geen] 1 2 = 0 := by decide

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

/-- Art. 4:233 lid 1: wat een erfgenaam van deze gift bij de verdeling inbrengt: de waarde volgens art. 4:66 en 4:68, met de rente sinds het openvallen. -/
@[artikel "4:233" 1]
def Inbrenggift.metRente (g : Inbrenggift) (dagenSindsOpenvallen : Nat) : Nat := art4_233_metRente g.inTeBrengen dagenSindsOpenvallen

/-- De rente loopt pas vanaf het openvallen, hoe oud de gift ook is: na een jaar is € 10.000 er € 10.600, en zo gaat zij de verdeling in. -/
theorem art4_233_rente (w : Nat) : let g : Inbrenggift := { gift := { vorm := .gewoon 10000, prestatie := 0 }, bijGift := .geheel }
    art4_233_metRente w 0 = w ∧ g.metRente 365 = 10600 ∧ inbrengverdeling 19400 [(1, g.metRente 365), (1, 0)] = [4400, 15000] := by
  refine ⟨by simp [art4_233_metRente], by decide, by decide⟩

/-- Art. 4:233 lid 1 als de inbreng maar voor sommige erfgenamen verplicht is ("te wier behoeve"): alleen het gedeelte dat aan hem en die erfgenamen samen toekomt, wordt met de inbreng vermeerderd en opnieuw verdeeld; de anderen krijgen hun gewone deel. `erfgenamen`: gewicht, inbreng en of hij tot
deze groep hoort. -/
@[artikel "4:229" 1, artikel "4:233" 1]
def inbrengBinnenGroep (boedel : Nat) (erfgenamen : List (Nat × Nat × Bool)) : List Nat :=
  let gewicht := (erfgenamen.map (·.1)).sum
  let groep := erfgenamen.filter (·.2.2)
  let binnen := inbrengverdeling (boedel * (groep.map (·.1)).sum / gewicht) (groep.map fun e => (e.1, e.2.1))
  voegSamen boedel gewicht erfgenamen binnen
where
  /-- De uitkomsten van de groep op hun plaats tussen de gewone delen. -/
  voegSamen (boedel gewicht : Nat) : List (Nat × Nat × Bool) → List Nat → List Nat
    | [], _ => []
    | (_, _, true) :: es, b :: bs => b :: voegSamen boedel gewicht es bs
    | (g, _, _) :: es, bs => boedel * g / gewicht :: voegSamen boedel gewicht es bs

/-- **Moet Anna haar € 30.000 alleen tegenover Bram inbrengen, dan merkt Cas er niets van**: van € 90.000 krijgt hij zijn derde, en Anna en Bram delen de rest met de gift erbij. Geldt de inbreng voor iedereen, dan is het de gewone verdeling. -/
theorem art4_233_alleenBram : inbrengBinnenGroep 90000 [(1, 30000, true), (1, 0, true), (1, 0, false)] = [15000, 45000, 30000] ∧ inbrengBinnenGroep 90000 [(1, 30000, true), (1, 0, true), (1, 0, true)] = inbrengverdeling 90000 [(1, 30000), (1, 0), (1, 0)] := by decide

/-- Art. 4:232 lid 1: verandert inbreng iets tegenover schuldeisers? Nee: een erfgenaam blijft gebonden zoals art. 4:182 lid 2 zegt, naar zijn erfdeel of hoofdelijk. -/
@[artikel "4:232" 1]
def art4_232_verbonden (schuld : Nat) (erfdelen _inbreng : List Nat) (hoofdelijk : Bool := false) : List Nat := art4_182_verbondenVoor schuld erfdelen hoofdelijk

/-- Een erfdeel met de inbreng die erop rust. -/
@[artikel "4:232" 2]
structure Erfdeelmetinbreng where
  eigenaar : String
  gewicht : Nat
  inbreng : Nat
  deriving DecidableEq, Repr

/-- Art. 4:232 lid 2: gaat een erfdeel van `van` op `naar` over, dan gaan zijn recht op en zijn verplichting tot inbreng mee. -/
@[artikel "4:232" 2]
def art4_232_overgang (delen : List Erfdeelmetinbreng) (van naar : String) : List Erfdeelmetinbreng := delen.map fun d => if d.eigenaar == van then { d with eigenaar := naar } else d

/-- **Wie door inbreng niets uit de boedel krijgt, moet vaders schulden toch voor zijn deel betalen** als hij zuiver aanvaardde. -/
theorem art4_232_schulden (i : List Nat) : (inbrengverdeling 60000 [(1, 120000), (1, 0), (1, 0)]).headD 1 = 0 ∧ art4_232_verbonden 9000 [1, 1, 1] i = [3000, 3000, 3000] ∧ art4_232_verbonden 9000 [1, 1, 1] i true = [9000, 9000, 9000] := by
  refine ⟨by decide, by simp [art4_232_verbonden, art4_182_verbondenVoor, evenredig], by simp [art4_232_verbonden, art4_182_verbondenVoor]⟩

/-- **Koop je een erfdeel, dan koop je de inbreng mee**: wat er per erfdeel uit de boedel komt, verandert niet door de verkoop, en de koper van Anna's deel krijgt wat Anna had gekregen. -/
theorem art4_232_koper (b : Nat) (ds : List Erfdeelmetinbreng) (v n : String) : inbrengverdeling b ((art4_232_overgang ds v n).map fun d => (d.gewicht, d.inbreng)) = inbrengverdeling b (ds.map fun d => (d.gewicht, d.inbreng)) ∧
    art4_232_overgang [⟨"Anna", 1, 30000⟩, ⟨"Bram", 1, 0⟩] "Anna" "koper" = [⟨"koper", 1, 30000⟩, ⟨"Bram", 1, 0⟩] := by
  refine ⟨?_, by decide⟩
  congr 1
  simp only [art4_232_overgang, List.map_map]
  exact List.map_congr_left fun d _ => by simp only [Function.comp]; split <;> rfl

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

/-- Is inbreng tot € 1 voorgeschreven, dan moet die ene euro worden ingebracht; zonder voorschrift niets. -/
theorem art4_229_eenEuro (d : Dag) : ({ gift := { vorm := .gewoon 5000, prestatie := d }, bijGift := .tot 1 } : Inbrenggift).verplicht = true ∧ ({ gift := { vorm := .gewoon 5000, prestatie := d } } : Inbrenggift).verplicht = false := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
