import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling

/-!
# Burgerlijk Wetboek Boek 4, titel 3, afdeling 1: het recht van kinderen op goederen (art. 4:19–4:27)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Komt er een stiefouder in het spel, dan kan een kind in plaats van geld goederen vragen: de "wilsrechten". Zolang de ouder of stiefouder
leeft, houdt die meestal het vruchtgebruik (Boek 3, titel 8).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De vier gevallen (art. 4:19–4:22) -/

/-- Van wie het kind nog geld krijgt uit de wettelijke verdeling, en hoe het die vergaat. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
inductive Verdelingsschuldenaar where
  /-- De eigen langstlevende ouder leeft. `aangifteNieuwHuwelijk`: hij heeft aangifte gedaan van zijn voornemen opnieuw te trouwen. -/
  | ouderLeeft (aangifteNieuwHuwelijk : Bool)
  /-- De eigen langstlevende ouder is overleden. `gehuwd`: hij was bij zijn overlijden gehuwd; `verdeeldNaar13`: zijn nalatenschap is verdeeld volgens art. 4:13. -/
  | ouderOverleden (gehuwd verdeeldNaar13 : Bool)
  | stiefouderLeeft
  | stiefouderOverleden
  deriving DecidableEq, Repr

/-- Wie de goederen moet overdragen. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
inductive Overdrachtsplichtige where
  | ouder
  | stiefouder
  | erfgenamenVanOuder
  | erfgenamenVanStiefouder
  deriving DecidableEq, Repr

/-- Art. 4:19–4:22: wie op verzoek goederen moet overdragen, en of die dan het vruchtgebruik houdt (tenzij hij daarvan afziet). `none`: het kind heeft alleen recht op geld. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
def Verdelingsschuldenaar.overdracht : Verdelingsschuldenaar → Option (Overdrachtsplichtige × Bool)
  | .ouderLeeft aangifte => if aangifte then some (.ouder, true) else none
  | .ouderOverleden gehuwd naar13 => if gehuwd then some (if naar13 then .stiefouder else .erfgenamenVanOuder, false) else none
  | .stiefouderLeeft => some (.stiefouder, true)
  | .stiefouderOverleden => some (.erfgenamenVanStiefouder, false)

/-- **Zolang er geen stiefouder in beeld is, kan een kind geen spullen vragen.** Bij een overleden ouder die alleen achterbleef erft het immers zelf. -/
theorem art4_19_geenStiefouder (n : Bool) : (Verdelingsschuldenaar.ouderLeeft false).overdracht = none ∧ (Verdelingsschuldenaar.ouderOverleden false n).overdracht = none ∧
    (Verdelingsschuldenaar.ouderLeeft true).overdracht = some (.ouder, true) := by cases n <;> decide

/-- **Wie leeft, houdt het gebruik; is hij dood, dan krijgt het kind de volle eigendom.** -/
theorem art4_21_vruchtgebruikBijLeven (v : Verdelingsschuldenaar) (p : Overdrachtsplichtige) (b : Bool) (h : v.overdracht = some (p, b)) :
    b = (match v with | .ouderLeeft _ | .stiefouderLeeft => true | _ => false) := by
  cases v with
  | ouderLeeft a => cases a <;> cases h; rfl
  | ouderOverleden g n => cases g <;> cases h; rfl
  | stiefouderLeeft => cases h; rfl
  | stiefouderOverleden => cases h; rfl

/-- **Erft de stiefouder niets van vader, dan moeten vaders erfgenamen de spullen van moeder teruggeven** (art. 4:20, tweede zin). -/
theorem art4_20_onterfdeStiefouder : (Verdelingsschuldenaar.ouderOverleden true false).overdracht = some (.erfgenamenVanOuder, false) ∧
    (Verdelingsschuldenaar.ouderOverleden true true).overdracht = some (.stiefouder, false) := by decide

/-- Art. 4:19–4:22: de hoogste waarde die het kind aan goederen kan vragen: de vordering met de verhoging. -/
@[artikel "4:19", artikel "4:20", artikel "4:21", artikel "4:22"]
def wilsrechtHoogstens (hoofdsom verhoging : Nat) : Nat := hoofdsom + verhoging

/-! ## Het vruchtgebruik van de langstlevende (art. 4:23) -/

/-- Op grond waarvan de kantonrechter vervreemden of bezwaren toestaat (art. 4:23 lid 1 onder b en lid 2). -/
@[artikel "4:23" 1, artikel "4:23" 2]
structure Verzorgingsgrond where
  /-- Voor zijn verzorging nodig. -/
  verzorging : Bool := false
  /-- Nodig om de schulden van de nalatenschap te voldoen (art. 4:13 lid 2). -/
  schuldenNalatenschap : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 1 onder b: wanneer de kantonrechter kan machtigen: in de gewone gevallen van art. 3:212 lid 3, en ook als de verzorging of de schulden dat nodig maken. -/
@[artikel "4:23" 1]
def art4_23_machtiging (gewoon212 : Bool) (g : Verzorgingsgrond) : Bool := gewoon212 || g.verzorging || g.schuldenNalatenschap

/-- Art. 4:23 lid 2: kan de kantonrechter de echtgenoot laten vervreemden en verteren (art. 3:215)? Alleen op zijn verzoek; de hoofdgerechtigde wordt opgeroepen. -/
@[artikel "4:23" 2]
def art4_23_verteren (g : Verzorgingsgrond) (verzoekEchtgenoot hoofdgerechtigdeOpgeroepen : Bool) : Bool :=
  (g.verzorging || g.schuldenNalatenschap) && verzoekEchtgenoot && hoofdgerechtigdeOpgeroepen

/-- **De weduwe kan het huis verkopen om haar verpleging te betalen, ook als dat de kinderen schaadt.** Een gewone vruchtgebruiker kan dat niet (art. 3:212 lid 3). -/
theorem art4_23_verpleging : art3_212_machtiging true true = false ∧ art4_23_machtiging (art3_212_machtiging true true) { verzorging := true } = true ∧
    art4_23_machtiging (art3_212_machtiging true true) {} = false ∧ art4_23_verteren { verzorging := true } true false = false ∧ art4_23_verteren { verzorging := true } true true = true := by decide

/-- De plichten van een gewone vruchtgebruiker die art. 4:23 lid 1 onder a en lid 5 raakt. -/
@[artikel "4:23" 1, artikel "4:23" 5]
structure Vruchtgebruikregime where
  jaarlijkseOpgave : Bool
  waarborg : Waarborg
  /-- Mag hij het recht zelf overdragen of bezwaren? -/
  overdraagbaar : Bool
  deriving DecidableEq, Repr

/-- Het gewone regime van Boek 3, een jaar na de vorige opgave. -/
def vruchtgebruikregimeBoek3 (vorige op : Dag) (vrijgesteld bewind : Bool) : Vruchtgebruikregime :=
  { jaarlijkseOpgave := art3_205_opgaveVerschuldigd vorige op, waarborg := art3_206_waarborg vrijgesteld bewind, overdraagbaar := GebruikVorm.vruchtgebruik.overTeDragenOfTeVerhuren }

/-- Art. 4:23 lid 1 onder a en lid 5: geen opgave, geen zekerheid, geen jaarlijks tonen, en geen overdracht of bezwaring. -/
@[artikel "4:23" 1, artikel "4:23" 5]
def art4_23_regime : Vruchtgebruikregime := { jaarlijkseOpgave := false, waarborg := .geen, overdraagbaar := false }

/-- **De langstlevende hoeft minder te bewijzen dan een gewone vruchtgebruiker, maar kan haar recht niet verkopen.** Zelfs wie bij gewoon vruchtgebruik is vrijgesteld, moet de spullen nog elk jaar laten zien. -/
theorem art4_23_lichter (v op : Dag) (b w : Bool) (h : jarenLater v 1 ≤ op) : (vruchtgebruikregimeBoek3 v op b w).jaarlijkseOpgave = true ∧ art4_23_regime.jaarlijkseOpgave = false ∧
    (vruchtgebruikregimeBoek3 v op true w).waarborg = .jaarlijksTonen ∧ art4_23_regime.waarborg = .geen ∧ (vruchtgebruikregimeBoek3 v op b w).overdraagbaar = true ∧ art4_23_regime.overdraagbaar = false := by
  simp [vruchtgebruikregimeBoek3, art4_23_regime, art3_205_opgaveVerschuldigd, art3_206_waarborg, GebruikVorm.overTeDragenOfTeVerhuren, h]

/-- Art. 4:23 lid 3: wat de hoofdgerechtigde krijgt als de echtgenoot een goed vervreemdt: een vordering ter grootte van de waarde op dat moment, niet de opbrengst zelf. `andersOvereengekomen`: dan geldt art. 3:213. Op de vordering loopt de verhoging van art. 4:13 lid 4 vanaf de vervreemding. -/
@[artikel "4:23" 3]
def art4_23_naVervreemding (andersOvereengekomen : Bool) (waarde : Nat) (voet : Dag → Nat) (vervreemd : Dag) (jaren : Nat) : Option Nat :=
  if andersOvereengekomen then none else some (waarde + art4_13_verhoging voet none waarde vervreemd jaren)

/-- **Verkoopt de weduwe het huis, dan is de koopprijs van haar; het kind krijgt een vordering op haar.** Bij gewoon vruchtgebruik wordt de prijs van de hoofdgerechtigde (art. 3:213). -/
theorem art4_23_verkocht (w : Nat) (voet : Dag → Nat) (d : Dag) (n : Nat) (h : ∀ d, voet d ≤ 600) : art4_23_naVervreemding false w voet d n = some w ∧ Ontvangst.inDePlaats.vanVruchtgebruiker = false := by
  simp [art4_23_naVervreemding, art4_13_geenGroei voet h, Ontvangst.vanVruchtgebruiker]

/-- Art. 4:23 lid 4: wie nadere regelingen over het vruchtgebruik kan treffen: samen, of de kantonrechter op verzoek van een van beiden. -/
@[artikel "4:23" 4]
def art4_23_nadereRegeling (echtgenoot hoofdgerechtigde kantonrechterOpVerzoek : Bool) : Bool := (echtgenoot && hoofdgerechtigde) || kantonrechterOpVerzoek

/-- De schulden waarvoor een schuldeiser het bezwaarde goed uitwint (art. 4:23 lid 6). -/
@[artikel "4:23" 6]
inductive Vruchtgebruikverhaal where
  | schuldNalatenschap
  /-- Een schuld van de echtgenoot waarvoor de gemeenschap met de erflater uitgewonnen kon worden. -/
  | gemeenschapsschuldEchtgenoot
  | andereSchuld
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 6: houdt het vruchtgebruik stand tegen deze schuldeiser? Zo niet, dan krijgt de echtgenoot ook geen vergoeding naar art. 3:282. -/
@[artikel "4:23" 6]
def Vruchtgebruikverhaal.vruchtgebruikWerkt : Vruchtgebruikverhaal → Bool
  | .schuldNalatenschap | .gemeenschapsschuldEchtgenoot => false
  | .andereSchuld => true

/-- **De bank van de overledene kan het huis vrij van vruchtgebruik verkopen, de schuldeiser van het kind niet.** Een van beiden alleen kan de regeling niet veranderen. -/
theorem art4_23_uitwinning : Vruchtgebruikverhaal.schuldNalatenschap.vruchtgebruikWerkt = false ∧ Vruchtgebruikverhaal.andereSchuld.vruchtgebruikWerkt = true ∧
    art4_23_nadereRegeling true false false = false ∧ art4_23_nadereRegeling true true false = true := by decide

/-! ## Welke goederen (art. 4:24) -/

/-- Waar een goed van de ouder of stiefouder vandaan komt (art. 4:24). -/
@[artikel "4:24" 1, artikel "4:24" 2]
inductive Goedherkomst where
  /-- Uit de nalatenschap van de eerst overledene. -/
  | nalatenschap
  /-- Uit de huwelijksgemeenschap die door diens overlijden is ontbonden; `vanZijdeStiefouder`: het viel van de kant van de stiefouder in de gemeenschap. -/
  | gemeenschap (vanZijdeStiefouder : Bool)
  /-- Later gekocht: `daaruit` en `anders`: hoeveel van de prijs uit die boedel kwam en hoeveel uit andere middelen. Geleend geld telt in geen van beide mee. -/
  | inDePlaats (daaruit anders : Nat)
  /-- Bewezen: heeft er niets mee te maken. -/
  | buitenBoedel
  /-- Er is niets bewezen. -/
  | onbekend
  deriving DecidableEq, Repr

/-- Art. 4:24: valt het goed onder de verplichting? `stiefouder`: het gaat om art. 4:21 of 4:22, waar goederen van de kant van de stiefouder zijn uitgezonderd (lid 1, tweede zin). Zonder bewijs wordt het vermoed eronder te vallen (lid 3). -/
@[artikel "4:24" 1, artikel "4:24" 2, artikel "4:24" 3]
def Goedherkomst.valtEronder (stiefouder : Bool) : Goedherkomst → Bool
  | .nalatenschap | .onbekend => true
  | .gemeenschap vanStief => !(stiefouder && vanStief)
  | .inDePlaats daaruit anders => decide (anders ≤ daaruit)
  | .buitenBoedel => false

/-- **Precies half betaald uit vaders erfenis is genoeg.** Alleen "minder dan de helft" valt erbuiten. -/
theorem art4_24_helft (s : Bool) : (Goedherkomst.inDePlaats 5000 5000).valtEronder s = true ∧ (Goedherkomst.inDePlaats 4999 5001).valtEronder s = false := by cases s <;> decide

/-- **De piano die stiefmoeder zelf inbracht, kan een kind niet opeisen zolang zij de schuldenaar is, wel als zij via art. 4:20 aan de beurt komt.** Kan zij niets bewijzen, dan telt het goed mee. -/
theorem art4_24_piano : (Goedherkomst.gemeenschap true).valtEronder true = false ∧ (Goedherkomst.gemeenschap true).valtEronder false = true ∧ Goedherkomst.onbekend.valtEronder true = true := by decide

/-! ## Hoe het verzoek werkt (art. 4:25 en 4:26) -/

/-- Art. 4:25 lid 1: wat na de overdracht van het geld overblijft: de volle waarde op de dag van overdracht, ook als het vruchtgebruik eraf ging, eerst op de hoofdsom. Meer waarde dan de vordering kan het kind niet vragen. -/
@[artikel "4:25" 1]
def art4_25_rest (hoofdsom verhoging waardeOpOverdracht : Nat) : Option (Nat × Nat) :=
  if waardeOpOverdracht ≤ wilsrechtHoogstens hoofdsom verhoging then some (art4_17_rest hoofdsom verhoging waardeOpOverdracht) else none

/-- **Bij overdracht telt de waarde van nu, niet die bij het overlijden, en het vruchtgebruik geeft geen korting.** Een schilderij van € 40.000 kost een kind met een vordering van € 50.000 en € 3.000 verhoging € 40.000 van de hoofdsom. -/
theorem art4_25_schilderij : art4_25_rest 50000 3000 40000 = some (10000, 3000) ∧ art4_25_rest 50000 3000 53000 = some (0, 0) ∧ art4_25_rest 50000 3000 53001 = none := by decide

/-- Wie ervan moet weten (art. 4:25 lid 2 en 3): alle andere kinderen die ook een verzoek kunnen doen. -/
@[artikel "4:25" 2, artikel "4:25" 3]
def art4_25_inlichten (kinderenMetRecht : List String) (betrokken : String) : List String := kinderenMetRecht.filter (· != betrokken)

/-- Art. 4:25 lid 3: is het verzoek nog op tijd als er een redelijke termijn is gesteld? -/
@[artikel "4:25" 3]
def art4_25_opTijd (termijnTot : Option Dag) (verzoek : Dag) : Bool := termijnTot.all (verzoek ≤ ·)

/-- **Zonder gestelde termijn kan het kind jaren later nog om de spullen vragen.** Wie zelf het verzoek doet, hoeft alleen de anderen in te lichten. -/
theorem art4_25_geenTermijn (d t : Dag) (h : t < d) : art4_25_opTijd none d = true ∧ art4_25_opTijd (some t) d = false ∧ art4_25_inlichten ["Anna", "Bram", "Cas"] "Bram" = ["Anna", "Cas"] := by
  refine ⟨rfl, by simp [art4_25_opTijd, h], by decide⟩

/-- Art. 4:25 lid 4: wie krijgt een goed dat meer kinderen willen? Zonder overeenstemming beslist op verzoek de kantonrechter naar billijkheid. -/
@[artikel "4:25" 4]
def art4_25_toewijzing (overeenstemming kantonrechter : Option String) : Option String := overeenstemming.or kantonrechter

/-- Wat de erflater met de plichten van art. 4:19–4:22 deed (art. 4:25 lid 6). -/
@[artikel "4:25" 6]
inductive Testamentregeling where
  | geen
  | opgeheven
  /-- Uitgebreid: ook buiten de vier gevallen. -/
  | uitgebreid
  deriving DecidableEq, Repr

/-- Art. 4:25 lid 5 en 6: heeft het kind het recht nog? `vorderingOvergedragen`: het kind droeg de hele vordering aan een ander over. -/
@[artikel "4:25" 5, artikel "4:25" 6]
def art4_25_heeftRecht (v : Verdelingsschuldenaar) (t : Testamentregeling) (vorderingOvergedragen : Bool) : Bool :=
  !vorderingOvergedragen && match t with
    | .geen => v.overdracht.isSome
    | .opgeheven => false
    | .uitgebreid => true

/-- **Vader kan bij testament regelen dat zijn vrouw de spullen houdt, ook als zij hertrouwt**; en wie zijn vordering verkoopt, verkoopt het recht op de spullen niet mee: het vervalt. -/
theorem art4_25_testament (v : Verdelingsschuldenaar) (t : Testamentregeling) : art4_25_heeftRecht v .opgeheven false = false ∧ art4_25_heeftRecht v t true = false ∧
    art4_25_heeftRecht (.ouderLeeft false) .uitgebreid false = true ∧ art4_25_toewijzing none none = none ∧ art4_25_toewijzing (some "Anna") (some "Bram") = some "Anna" := by
  refine ⟨rfl, rfl, by decide, rfl, rfl⟩

/-- Art. 4:26 lid 1 en 2: de laatste dag waarop de vertegenwoordiger zijn voornemen meldt aan de kantonrechter: drie maanden nadat het kind het recht kreeg, of na zijn benoeming als het kind geen vertegenwoordiger had. -/
@[artikel "4:26" 1, artikel "4:26" 2]
def art4_26_meldenTot (rechtVerkregen : Dag) (vertegenwoordigerBenoemd : Option Dag) : Option Dag := AlgemeneTermijnenwet.einddag (vertegenwoordigerBenoemd.getD rechtVerkregen) (.maanden 3)

/-- Wat de kantonrechter besliste over het voornemen om geen verzoek te doen (art. 4:26 lid 3). -/
@[artikel "4:26" 1, artikel "4:26" 3]
inductive Afzien where
  | nietBeslist
  | goedkeuringOnthouden
  /-- `laterAlsnog`: de kantonrechter bepaalde dat het later toch kan. -/
  | goedgekeurd (laterAlsnog : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:26 lid 3: kan het kind het verzoek nog doen? -/
@[artikel "4:26" 3]
def Afzien.kanAlsnog : Afzien → Bool
  | .nietBeslist | .goedkeuringOnthouden => true
  | .goedgekeurd l => l

/-- **Ziet een voogd met goedkeuring van de spullen af, dan zit het kind daar later aan vast.** De melding moet binnen drie maanden; zonder voogd wacht de termijn op de benoeming. -/
theorem art4_26_voogd : (Afzien.goedgekeurd false).kanAlsnog = false ∧ Afzien.nietBeslist.kanAlsnog = true ∧ (Afzien.goedgekeurd true).kanAlsnog = true ∧
    art4_26_meldenTot (Datum.nr ⟨2026, 1, 15⟩) none = some (Datum.nr ⟨2026, 4, 15⟩) ∧ art4_26_meldenTot (Datum.nr ⟨2026, 1, 15⟩) (some (Datum.nr ⟨2026, 6, 9⟩)) = some (Datum.nr ⟨2026, 9, 9⟩) := by decide +kernel

/-- Wie het recht uitoefent als het kind niet vrij is (art. 4:26 lid 2). -/
@[artikel "4:26" 2]
def art4_26_uitoefenaar : StaatEchtgenoot → String
  | .surseance => "kind met medewerking van de bewindvoerder"
  | .gewoon => "kind"
  | s => s.verklaarder

/-- Voor een failliet kind beslist dezelfde persoon als voor een failliete echtgenoot (art. 4:18 lid 3). -/
theorem art4_26_alsArt18 : art4_26_uitoefenaar .failliet = StaatEchtgenoot.failliet.verklaarder ∧ art4_26_uitoefenaar .gewoon = "kind" := by decide

/-! ## Stiefkinderen meenemen (art. 4:27) -/

/-- Art. 4:27: hoeveel kinderen in de wettelijke verdeling meedelen. Een stiefkind doet alleen mee als het testament dat zegt. -/
@[artikel "4:27"]
def art4_27_meedelend (eigenKinderen stiefkinderen : Nat) (testamentBetrektStiefkinderen : Bool) : Nat := eigenKinderen + if testamentBetrektStiefkinderen then stiefkinderen else 0

/-- **Zonder eigen kinderen kan een testament met stiefkinderen de wettelijke verdeling toch laten werken**; zonder testament erven stiefkinderen niets. -/
theorem art4_27_alleenStiefkinderen (n : Nat) : art4_13_vanToepassing true .gehuwd (art4_27_meedelend 0 (n + 1) false) false = false ∧
    art4_13_vanToepassing true .gehuwd (art4_27_meedelend 0 (n + 1) true) false = true := by simp [art4_27_meedelend, art4_13_vanToepassing, Relatie.echtgenootInTitel3, Relatie.echtgenootInBoek4]

end Wetgeving.BurgerlijkWetboek
