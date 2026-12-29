import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Werkwijze

/-!
# Wet op de ondernemingsraden, art. 17, 18 en 20–22a: tijd, geld, geheimhouding en bescherming

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-! ## Uren en scholingsdagen (art. 17 en 18) -/

/-- Waar iemand medezeggenschapswerk doet (art. 18 lid 1–3). `inRaad`: lid van de ondernemingsraad; `commissies`: de commissies waarin hij zit. -/
@[artikel "18" 1, artikel "18" 2, artikel "18" 3]
structure Zetels where
  inRaad : Bool
  commissies : List Commissiesoort := []
  deriving DecidableEq, Repr

/-- Art. 18 lid 2: scholing is er voor raadsleden en leden van een vaste commissie of onderdeelcommissie. -/
@[artikel "18" 2]
def Zetels.inScholingscommissie (z : Zetels) : Bool := z.commissies.any fun c => c == .vast || c == .onderdeel

/-- Art. 18 lid 1 en 3: het minste aantal uren per jaar voor beraad en overleg, in werktijd en met loon. -/
@[artikel "18" 1, artikel "18" 3]
def Zetels.minimumUren (z : Zetels) : Nat := if z.inRaad || !z.commissies.isEmpty then 60 else 0

/-- Art. 18 lid 2 en 3: het minste aantal scholingsdagen per jaar. Leeskeuze: "lid … van een commissie" onder c is een commissie als onder a en b, dus een
vaste of een onderdeelcommissie. -/
@[artikel "18" 2, artikel "18" 3]
def Zetels.minimumDagen (z : Zetels) : Nat :=
  match z.inRaad, z.inScholingscommissie with
  | false, false => 0
  | false, true => 3
  | true, false => 5
  | true, true => 8

/-- Naar de letter: onder c staat alleen "een commissie", dus ook een voorbereidingscommissie telt. -/
@[artikel "18" 3]
def Zetels.minimumDagenLetterlijk (z : Zetels) : Nat := if z.inRaad && !z.commissies.isEmpty then 8 else z.minimumDagen

/-- **De twee functies tellen op**: vijf dagen voor de raad en drie voor de commissie zijn samen acht. -/
theorem dagen_optellen (cs : List Commissiesoort) :
    (Zetels.mk true cs).minimumDagen = (Zetels.mk true []).minimumDagen + (Zetels.mk false cs).minimumDagen := by
  simp only [Zetels.minimumDagen, Zetels.inScholingscommissie, List.any_nil]
  cases cs.any _ <;> rfl

/-- **Een raadslid dat ook in een voorbereidingscommissie zit, valt onder b én onder c.** Hij is geen lid van "een in het tweede lid bedoelde commissie"
(b: vijf dagen), maar wel van "een commissie" (c: acht dagen). -/
theorem dagen_bEnC : (Zetels.mk true [.voorbereiding]).minimumDagen = 5 ∧ (Zetels.mk true [.voorbereiding]).minimumDagenLetterlijk = 8 := by decide

/-- Wie alleen in een voorbereidingscommissie zit, krijgt wel zestig uur maar geen scholing. -/
theorem voorbereiding_geenScholing : (Zetels.mk false [.voorbereiding]).minimumUren = 60 ∧ (Zetels.mk false [.voorbereiding]).minimumDagen = 0 := by decide

/-- De afspraak van ondernemer en raad over uren en dagen (art. 18 lid 3). -/
@[artikel "18" 3]
structure Tijdsafspraak where
  uren : Nat
  dagen : Nat
  /-- Zoveel als zij voor hun taak redelijkerwijze nodig hebben (oordeel). -/
  redelijkNodig : Bool
  deriving DecidableEq, Repr

/-- Art. 18 lid 3: de afspraak is genoeg. Het minimum is geen norm: is meer nodig, dan moet er meer. -/
@[artikel "18" 1, artikel "18" 2, artikel "18" 3]
def Tijdsafspraak.voldoet (t : Tijdsafspraak) (z : Zetels) : Bool :=
  t.redelijkNodig && decide (z.minimumUren ≤ t.uren) && decide (z.minimumDagen ≤ t.dagen)

/-- **De raad kan zijn eigen minimum niet weggeven.** Een afspraak van veertig uur of vier scholingsdagen voldoet voor geen enkel raadslid, ook niet als
iedereen haar redelijk vindt. -/
theorem afspraak_ondergrens (t : Tijdsafspraak) (cs : List Commissiesoort) (h : t.uren < 60 ∨ t.dagen < 5) : t.voldoet ⟨true, cs⟩ = false := by
  have hd : 5 ≤ (Zetels.mk true cs).minimumDagen := by unfold Zetels.minimumDagen; split <;> simp_all
  have hu : (Zetels.mk true cs).minimumUren = 60 := rfl
  simp only [Tijdsafspraak.voldoet, hu, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- Waarmee een (commissie)lid zijn tijd besteedt (art. 17 lid 3, 18 lid 1 en 2). -/
@[artikel "17" 3, artikel "18" 1, artikel "18" 2]
inductive Tijdsbesteding where
  /-- Art. 17 lid 3: een vergadering van de raad of een commissie. -/
  | vergadering
  /-- Art. 18 lid 1. -/
  | beraad
  /-- Art. 18 lid 2. -/
  | scholing
  | anders
  deriving DecidableEq, Repr

/-- Art. 17 lid 3 en 18 lid 1 en 2: het loon loopt door. Voor vergaderingen geldt geen maximum; beraad en scholing binnen de afgesproken uren en dagen. -/
@[artikel "17" 3, artikel "18" 1, artikel "18" 2]
def Tijdsbesteding.loonBehouden (binnenAfspraak : Bool) : Tijdsbesteding → Bool
  | .vergadering => true
  | .beraad | .scholing => binnenAfspraak
  | .anders => false

/-- **Vergaderen gaat niet van de zestig uur af.** Ook als de afgesproken uren op zijn, wordt een vergadering doorbetaald. -/
theorem vergadering_altijdLoon (b : Tijdsbesteding) : b.loonBehouden false = true ↔ b = .vergadering := by cases b <;> decide

/-- Art. 17 lid 1: een voorziening moet ter beschikking komen als de ondernemer er zelf over beschikt en zij redelijkerwijze nodig is. Geldt voor de raad,
zijn commissies en een toegevoegde secretaris. -/
@[artikel "17" 1]
def art17_lid1_toestaan (ondernemerBeschiktErover redelijkerwijzeNodig : Bool) : Bool := ondernemerBeschiktErover && redelijkerwijzeNodig

/-- Art. 17 lid 2: vergaderen buiten de normale arbeidstijd mag alleen als het binnen die tijd niet kan ("zoveel mogelijk"). -/
@[artikel "17" 2]
def art17_lid2_inOrde (inArbeidstijd mogelijkInArbeidstijd : Bool) : Bool := inArbeidstijd || !mogelijkInArbeidstijd

/-- **Een vergadering in de avond is geen verlies van loon, maar ook geen plicht.** Alleen als het overdag niet kan, wordt er buiten werktijd vergaderd; in
beide gevallen behoudt het lid zijn loon voor de tijd die hij daardoor niet werkte. -/
theorem vergaderen_overdag (m : Bool) (b : Bool) : art17_lid2_inOrde false m = !m ∧ Tijdsbesteding.vergadering.loonBehouden b = true := by cases m <;> exact ⟨rfl, rfl⟩

/-! ## Kosten (art. 22 en 22a) -/

/-- Een kostenpost van de raad of een commissie (art. 22). -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 3]
inductive Kostenpost where
  /-- Lid 1: gewone kosten van de taak. -/
  | gewoon
  /-- Lid 2: een deskundige (art. 16, of bij het overleg art. 23a lid 6). -/
  | deskundige
  /-- Lid 2: een rechtsgeding. -/
  | rechtsgeding
  /-- Lid 3: scholing en vorming. -/
  | scholing
  /-- Art. 17: voorzieningen en doorbetaald vergaderen. -/
  | voorzieningen
  /-- Art. 18 lid 1: doorbetaald beraad. -/
  | beraad
  deriving DecidableEq, Repr

/-- Art. 22 lid 4: een vast bedrag kan alle kosten omvatten, behalve die van art. 17 en 18 lid 1. Scholing (art. 18 lid 2) valt er dus wel onder. -/
@[artikel "22" 4]
def Kostenpost.inBudget (k : Kostenpost) : Bool := k != .voorzieningen && k != .beraad

/-- De afspraken en feiten waarvan afhangt wie betaalt (art. 22). -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 4]
structure Kostenfeiten where
  /-- Lid 1: redelijkerwijze noodzakelijk voor de taak (oordeel). -/
  noodzakelijk : Bool
  /-- Lid 2: de ondernemer wist het vooraf. -/
  voorafGemeld : Bool := false
  /-- Lid 4: het afgesproken jaarbedrag en wat daarvan over is, met deze post meegerekend. `none`: geen vast bedrag; `some true`: past erin. -/
  pastInBudget : Option Bool := none
  /-- Lid 4: de ondernemer stemt in met de overschrijding. -/
  overschrijdingAkkoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 22: komen de kosten voor rekening van de ondernemer? Met een vast bedrag kiest de raad zelf waaraan hij het uitgeeft. -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 3, artikel "22" 4]
def Kostenpost.voorOndernemer (k : Kostenpost) (f : Kostenfeiten) : Bool :=
  match f.pastInBudget, k.inBudget with
  | some past, true => past || f.overschrijdingAkkoord
  | _, _ => f.noodzakelijk && (f.voorafGemeld || !(k == .deskundige || k == .rechtsgeding))

/-- **Eerst melden, dan inhuren.** Zonder vast budget betaalt de ondernemer een advocaat of deskundige alleen als hij het vooraf wist, hoe nodig die ook was.
-/
theorem deskundige_eerstMelden (k : Kostenpost) (h : k = .deskundige ∨ k = .rechtsgeding) (n a : Bool) :
    k.voorOndernemer ⟨n, false, none, a⟩ = false := by rcases h with rfl | rfl <;> cases n <;> rfl

/-- **Een vast budget geeft vrijheid en legt een grens.** Binnen het bedrag hoeft de raad niets te melden of te rechtvaardigen; erboven betaalt de ondernemer
alleen als hij wil, ook voor kosten die nodig zijn. Voor vergaderen en beraad geldt de grens niet. -/
theorem budget_grens (n m : Bool) :
    Kostenpost.deskundige.voorOndernemer ⟨false, false, some true, false⟩ = true ∧ Kostenpost.scholing.voorOndernemer ⟨n, m, some false, false⟩ = false ∧
    Kostenpost.beraad.voorOndernemer ⟨true, m, some false, false⟩ = true := by cases n <;> cases m <;> decide

/-- **Voorzieningen en hun kosten horen bij elkaar.** Wat de ondernemer volgens art. 17 lid 1 moet toestaan omdat het nodig is, betaalt hij ook, zelfs als het
budget op is. -/
theorem art17_lid1_opKosten (b n v a : Bool) (p : Option Bool) (h : art17_lid1_toestaan b n = true) :
    Kostenpost.voorzieningen.voorOndernemer ⟨n, v, p, a⟩ = true := by
  simp only [art17_lid1_toestaan, Bool.and_eq_true] at h
  rcases p with _ | p <;> simp [Kostenpost.voorOndernemer, Kostenpost.inBudget, h.2]

/-- Een partij in een rechtsgeding tussen ondernemer en ondernemingsraad. -/
@[artikel "22a"]
inductive Procespartij where
  | ondernemer | ondernemingsraad
  deriving DecidableEq, Repr

/-- Art. 22a: alleen de ondernemer kan in de proceskosten worden veroordeeld. -/
@[artikel "22a"]
def art22a_kostenveroordelingMogelijk (verliezer : Procespartij) : Bool := verliezer == .ondernemer

/-- **Een verloren zaak kost de raad niets**, als hij haar vooraf meldde en zij redelijkerwijze nodig was: hij kan niet in de kosten van de ander worden
veroordeeld, en zijn eigen kosten zijn voor de ondernemer. -/
theorem raad_procedeertZonderRisico (a : Bool) :
    art22a_kostenveroordelingMogelijk .ondernemingsraad = false ∧ Kostenpost.rechtsgeding.voorOndernemer ⟨true, true, none, a⟩ = true := by decide +revert

/-! ## Geheimhouding (art. 20) -/

/-- Iets wat iemand in zijn functie hoort (art. 20 lid 1). -/
@[artikel "20" 1]
structure Vernomen where
  zakengeheim : Bool := false
  /-- De ondernemer, de raad of de commissie legde geheimhouding op. -/
  opgelegd : Bool := false
  /-- In verband met opgelegde geheimhouding moet hij het vertrouwelijke karakter begrijpen (oordeel). -/
  moetBegrijpen : Bool := false
  /-- Lid 7: de kantonrechter hief de opgelegde geheimhouding op. -/
  opgeheven : Bool := false
  deriving DecidableEq, Repr

/-- Tegen wie hij praat (art. 20 lid 3 en 4). -/
@[artikel "20" 3, artikel "20" 4]
inductive Gesprekspartner where
  /-- Lid 3: belast met een onderzoek in opdracht van de rechter naar de gang van zaken in de onderneming. -/
  | onderzoekerVanRechter
  /-- Lid 4: benaderd voor overleg. `toestemming`: vooraf van wie de geheimhouding oplegde; `verklaring`: hij beloofde schriftelijk geheimhouding. -/
  | adviseur (toestemming verklaring : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 20 lid 1 en 7: het is geheim. De kantonrechter kan alleen opgelegde geheimhouding opheffen; een bedrijfsgeheim blijft geheim. -/
@[artikel "20" 1, artikel "20" 7]
def Vernomen.geheim (v : Vernomen) : Bool := v.zakengeheim || ((v.opgelegd || v.moetBegrijpen) && !v.opgeheven)

/-- Art. 20 lid 1, 3, 4 en 6: mag hij het deze persoon vertellen? `nogInFunctie` maakt niet uit (lid 6). -/
@[artikel "20" 1, artikel "20" 2, artikel "20" 3, artikel "20" 4, artikel "20" 6]
def art20_magVertellen (v : Vernomen) (g : Gesprekspartner) (_nogInFunctie : Bool) : Bool :=
  !v.geheim || match g with
    | .onderzoekerVanRechter => true
    | .adviseur toestemming verklaring => toestemming && verklaring
    | .ander => false

/-- **Aftreden maakt de tong niet los.** -/
theorem art20_naAftreden (v : Vernomen) (g : Gesprekspartner) : art20_magVertellen v g false = art20_magVertellen v g true := rfl

/-- **De kantonrechter kan een echt bedrijfsgeheim niet vrijgeven.** Opheffen helpt alleen bij geheimhouding die is opgelegd. -/
theorem art20_lid7_alleenOpgelegd (o b : Bool) :
    art20_magVertellen ⟨false, o, b, true⟩ .ander true = true ∧ art20_magVertellen ⟨true, o, b, true⟩ .ander true = false := by cases o <;> cases b <;> decide

/-- Een advocaat inlichten kan pas na toestemming én een schriftelijke belofte van geheimhouding. -/
theorem art20_lid4_beideNodig (v : Vernomen) (hv : v.geheim = true) (t s n : Bool) : art20_magVertellen v (.adviseur t s) n = true ↔ t = true ∧ s = true := by
  simp [art20_magVertellen, hv]

/-- Het opleggen van geheimhouding (art. 20 lid 1, tweede en derde volzin, en lid 5). -/
@[artikel "20" 1, artikel "20" 5]
structure Oplegging where
  /-- Het voornemen is zoveel mogelijk vooraf gemeld. -/
  voorafGemeldOfOnmogelijk : Bool
  gegevensAangeduid : Bool
  duurVermeld : Bool
  /-- Meegedeeld of er personen zijn voor wie de geheimhouding niet geldt. -/
  uitzonderingenVermeld : Bool
  /-- Lid 5: een geweigerde toestemming voor overleg is gemotiveerd; `none`: er is niets geweigerd. -/
  weigeringGemotiveerd : Option Bool := none
  deriving DecidableEq, Repr

@[artikel "20" 1, artikel "20" 5]
def Oplegging.inOrde (o : Oplegging) : Bool :=
  o.voorafGemeldOfOnmogelijk && o.gegevensAangeduid && o.duurVermeld && o.uitzonderingenVermeld && o.weigeringGemotiveerd.getD true

/-- Geheimhouding "tot nader order" voldoet niet: de ondernemer zegt hoelang zij duurt. -/
theorem oplegging_duur (o : Oplegging) (h : o.duurVermeld = false) : o.inOrde = false := by simp [Oplegging.inOrde, h]

/-! ## Bescherming tegen benadeling (art. 21) -/

/-- Iemand die in verband met medezeggenschap bescherming zoekt (art. 21). -/
@[artikel "21"]
inductive Medezeggenschapsrol where
  /-- Staat of stond op een kandidatenlijst. -/
  | kandidaat (gewezen : Bool)
  | raadslid (gewezen : Bool)
  | commissielid (gewezen : Bool)
  /-- Door de ondernemer aan de raad toegevoegd. -/
  | secretaris
  /-- Neemt of nam het initiatief tot een ondernemingsraad. -/
  | initiatiefnemer
  | geen
  deriving DecidableEq, Repr

/-- Art. 21: beschermd tegen benadeling. Wie vroeger lid of kandidaat was, blijft dat. -/
@[artikel "21"]
def Medezeggenschapsrol.beschermd (r : Medezeggenschapsrol) : Bool := r != .geen

/-- Art. 21, eerste volzin: verboden benadeling: om die rol, in de positie in de onderneming. -/
@[artikel "21"]
def art21_verboden (r : Medezeggenschapsrol) (benadeeldInPositie vanwegeRol : Bool) : Bool := r.beschermd && benadeeldInPositie && vanwegeRol

/-- De rechter die over benadeling oordeelt (art. 21, slot). -/
@[artikel "21"]
inductive Rechtbankkamer where
  | kantonrechter | andereKamer
  deriving DecidableEq, Repr

/-- Wie de rechter vraagt om de ondernemer aan art. 21 te houden. -/
@[artikel "21"]
inductive Beschermingsverzoeker where
  | ondernemingsraad
  /-- Iemand die in de onderneming werkt. -/
  | personeelslid (rol : Medezeggenschapsrol)
  | ondernemer
  deriving DecidableEq, Repr

/-- Art. 21, vierde volzin: de raad kan het vragen, en iedereen die zelf beschermd is. -/
@[artikel "21"]
def Beschermingsverzoeker.magVragen : Beschermingsverzoeker → Bool
  | .ondernemingsraad => true
  | .personeelslid rol => rol.beschermd
  | .ondernemer => false

/-- **Een bezorgde collega kan niet voor een benadeeld raadslid naar de rechter**; de raad en het raadslid zelf kunnen dat wel, ook als het lid al is afgetreden. -/
theorem art21_wieVraagt (v : Beschermingsverzoeker) : (v.magVragen = false ↔ v = .personeelslid .geen ∨ v = .ondernemer) ∧
    (Beschermingsverzoeker.personeelslid (.raadslid true)).magVragen = true := by
  refine ⟨?_, rfl⟩
  cases v with
  | personeelslid r => cases r <;> simp [Beschermingsverzoeker.magVragen, Medezeggenschapsrol.beschermd]
  | _ => simp [Beschermingsverzoeker.magVragen]

/-- Art. 21, vierde en vijfde volzin: welke kamer van de rechtbank oordeelt. Voor iemand met een publiekrechtelijke aanstelling is dat niet de kantonrechter. -/
@[artikel "21"]
def art21_rechter (publiekrechtelijkAangesteld : Bool) : Rechtbankkamer := if publiekrechtelijkAangesteld then .andereKamer else .kantonrechter

/-- **Ook wie de raad nog moet oprichten, is beschermd**, en wie er allang uit is ook. -/
theorem art21_voorEnNa (r : Medezeggenschapsrol) (h : r = .initiatiefnemer ∨ r = .raadslid true ∨ r = .kandidaat true) : art21_verboden r true true = true := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- De bescherming geldt niet tegen elk nadeel: het moet om de rol gaan. -/
theorem art21_verband (r : Medezeggenschapsrol) (b : Bool) : art21_verboden r b false = false := by simp [art21_verboden]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Geheimhouding opleggen vraagt vier dingen vooraf, en een weigering van overleg een motivering. -/
theorem oplegging_elkeEis (v g d u : Bool) (w : Option Bool) : (Oplegging.mk v g d u w).inOrde = true ↔ v = true ∧ g = true ∧ d = true ∧ u = true ∧ w ≠ some false := by
  cases v <;> cases g <;> cases d <;> cases u <;> rcases w with _ | _ | _ <;> decide

/-- Zonder vast budget moeten de kosten nodig zijn, en bij een deskundige of rechtsgeding ook vooraf gemeld. -/
theorem kosten_elkeEis (k : Kostenpost) (n m a : Bool) : k.voorOndernemer ⟨n, m, none, a⟩ = true ↔ n = true ∧ (m = true ∨ (k ≠ .deskundige ∧ k ≠ .rechtsgeding)) := by
  cases k <;> cases n <;> cases m <;> cases a <;> decide

/-- Wat de ondernemer niet heeft, of wat niet nodig is, hoeft hij niet te geven. -/
theorem voorzieningen_elkeEis (b n : Bool) : art17_lid1_toestaan b n = true ↔ b = true ∧ n = true := by cases b <;> cases n <;> decide

/-- Een afspraak van zestig uur en vijf dagen is genoeg voor een gewoon raadslid, als zij ook redelijk is; voor wie in een vaste commissie zit, is acht dagen het minimum. -/
theorem afspraak_minimum (r : Bool) : (Tijdsafspraak.mk 60 5 r).voldoet ⟨true, []⟩ = r ∧ (Tijdsafspraak.mk 60 7 r).voldoet ⟨true, [.vast]⟩ = false ∧ (Tijdsafspraak.mk 60 8 r).voldoet ⟨true, [.onderdeel]⟩ = r ∧
    (Tijdsafspraak.mk 60 3 r).voldoet ⟨false, [.vast]⟩ = r := by cases r <;> decide

/-- Geheim is een bedrijfsgeheim, wat is opgelegd en wat iemand in dat verband moet begrijpen; de rest niet. -/
theorem geheim_soorten (z o b : Bool) : (Vernomen.mk z o b false).geheim = (z || o || b) := by cases z <;> cases o <;> cases b <;> rfl

/-- Benadeling is verboden als zij de positie raakt én met de rol te maken heeft; wie geen rol heeft, vindt hier geen bescherming. -/
theorem benadeling_elkeEis (p r : Bool) : art21_verboden .secretaris p r = (p && r) ∧ art21_verboden .geen p r = false := by cases p <;> cases r <;> decide

end Wetgeving.WetOpDeOndernemingsraden
