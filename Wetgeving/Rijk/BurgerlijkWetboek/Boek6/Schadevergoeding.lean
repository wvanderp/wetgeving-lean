import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.SchadeVanNaasten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 6: de wettelijke verplichting tot schadevergoeding (art. 6:95–6:106, 6:109 en 6:110)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Deze afdeling geldt voor elke wettelijke plicht tot schadevergoeding: onrechtmatige daad, tekortkoming, risicoaansprakelijkheid en wat Boek 7 en 8 daarbij bepalen. `Schadepost.komtInAanmerking` zegt welke posten tellen en
`Schadebegroting.vergoeding` wat er in centen overblijft na voordeel, eigen schuld, matiging en een wettelijk maximum. De incassokosten staan in `Incassokosten.lean`, de schade van naasten in `SchadeVanNaasten.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Smartengeld (art. 6:106) -/

/-- Wie een vergoeding kan vragen voor de aantasting van de nagedachtenis (art. 6:106 onder c). -/
@[artikel "6:106"]
inductive NagedachtenisGerechtigde where
  | echtgenoot (gescheidenTafelEnBed : Bool)
  | geregistreerdePartner
  | bloedverwant (v : Verwantschap)
  /-- Een ander, zoals een levensgezel of een aanverwant. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:106 onder c: "bloedverwant tot in de tweede graad" is gelezen als tot en met de tweede graad. -/
@[artikel "6:106"]
def NagedachtenisGerechtigde.gerechtigd : NagedachtenisGerechtigde → Bool
  | .echtgenoot g => !g
  | .geregistreerdePartner => true
  | .bloedverwant v => v.totEnMet 2
  | .ander => false

/-- De gronden voor vergoeding van nadeel dat geen vermogensschade is (art. 6:106). -/
@[artikel "6:106"]
inductive Smartengeldgrond where
  /-- Onder a: de aansprakelijke persoon had het oogmerk zulk nadeel toe te brengen. -/
  | oogmerk
  /-- Onder b. -/
  | aantastingPersoon (lichamelijkLetsel eerOfGoedeNaam andersInPersoonAangetast : Bool)
  /-- Onder c. `eerGeschaad`: de overledene had bij leven recht gehad op vergoeding wegens zijn eer of goede naam. -/
  | nagedachtenis (wie : NagedachtenisGerechtigde) (eerGeschaad : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:106: is er recht op een naar billijkheid vast te stellen vergoeding? -/
@[artikel "6:106"]
def Smartengeldgrond.recht : Smartengeldgrond → Bool
  | .oogmerk => true
  | .aantastingPersoon l e a => l || e || a
  | .nagedachtenis wie eer => wie.gerechtigd && eer

/-- **Een kleinkind kan opkomen voor de goede naam van zijn overleden grootouder, een neef, een levensgezel en een gescheiden echtgenoot niet.** Aan een levensgezel denkt art. 6:108 lid 4 bij affectieschade wel. -/
theorem art6_106_nagedachtenis : (Smartengeldgrond.nagedachtenis (.bloedverwant ⟨2, 0⟩) true).recht = true ∧ (Smartengeldgrond.nagedachtenis (.bloedverwant ⟨1, 2⟩) true).recht = false ∧
    (Smartengeldgrond.nagedachtenis .ander true).recht = false ∧ (Smartengeldgrond.nagedachtenis (.echtgenoot true) true).recht = false ∧ (Naastenband.levensgezel true).isNaaste = true := by decide

/-! ## Welke posten tellen (art. 6:95 en 6:96) -/

/-- Een schadepost (art. 6:95 lid 1 en 6:96 lid 1 en 2). -/
@[artikel "6:95" 1, artikel "6:96" 1, artikel "6:96" 2]
inductive Schadepost where
  | geledenVerlies
  | gederfdeWinst
  /-- Art. 6:96 lid 2 onder a: kosten ter voorkoming of beperking van schade die mocht worden verwacht. -/
  | voorkoming (redelijk : Bool)
  /-- Onder b: kosten ter vaststelling van schade en aansprakelijkheid. -/
  | vaststelling (redelijk : Bool)
  /-- Onder c: kosten ter verkrijging van voldoening buiten rechte. -/
  | voldoeningBuitenRechte (redelijk : Bool)
  /-- Ander nadeel: smartengeld (art. 6:106). -/
  | smartengeld (grond : Smartengeldgrond)
  /-- Ander nadeel: affectieschade bij letsel of overlijden (art. 6:107 en 6:108). -/
  | affectieBijLetsel (band : Naastenband) (ernstigEnBlijvend : Bool)
  | affectieBijOverlijden (band : Naastenband)
  /-- Ander nadeel waarvoor de wet niets regelt, zoals ergernis over een vertraagde levering. -/
  | overigNadeel
  deriving DecidableEq, Repr

/-- Vermogensschade, tegenover "ander nadeel" (art. 6:95 lid 1). -/
@[artikel "6:95" 1, artikel "6:96" 1]
def Schadepost.vermogensschade : Schadepost → Bool
  | .geledenVerlies | .gederfdeWinst | .voorkoming _ | .vaststelling _ | .voldoeningBuitenRechte _ => true
  | _ => false

/-- Art. 6:95 lid 1 en 6:96 lid 1–3: komt de post voor vergoeding in aanmerking? `proceskostenregels`: volgens art. 241 Rv gelden voor deze kosten de regels over de proceskosten; dat raakt alleen lid 2 onder b en c. -/
@[artikel "6:95" 1, artikel "6:96" 1, artikel "6:96" 2, artikel "6:96" 3]
def Schadepost.komtInAanmerking (proceskostenregels : Bool) : Schadepost → Bool
  | .geledenVerlies | .gederfdeWinst => true
  | .voorkoming r => r
  | .vaststelling r | .voldoeningBuitenRechte r => r && !proceskostenregels
  | .smartengeld g => g.recht
  | .affectieBijLetsel b e => (Letselpost.affectieschade b e).vergoed true
  | .affectieBijOverlijden b => (Overlijdenspost.affectieschade b).vergoed true
  | .overigNadeel => false

vereist WetboekVanBurgerlijkeRechtsvordering art "241" voor Schadepost.komtInAanmerking omdat "art. 6:96 lid 3: wanneer de regels over proceskosten gelden"

/-- **Ergernis alleen levert niets op.** Van het nadeel dat geen vermogensschade is, telt alleen wat de wet noemt; zonder letsel, geschonden eer of andere aantasting is er ook geen smartengeld. -/
theorem art6_95_alleenWatDeWetNoemt (p : Bool) : Schadepost.overigNadeel.komtInAanmerking p = false ∧ (Schadepost.smartengeld (.aantastingPersoon false false false)).komtInAanmerking p = false ∧
    (Schadepost.smartengeld (.aantastingPersoon true false false)).komtInAanmerking p = true := ⟨rfl, rfl, rfl⟩

/-- **Loopt er een proces, dan gaan de kosten van de expert en de advocaat via de proceskosten; de kosten om erger te voorkomen niet.** -/
theorem art6_96_lid3_proces : (Schadepost.vaststelling true).komtInAanmerking true = false ∧ (Schadepost.voldoeningBuitenRechte true).komtInAanmerking true = false ∧
    (Schadepost.voorkoming true).komtInAanmerking true = true := ⟨rfl, rfl, rfl⟩

/-- Art. 6:95 lid 2: is het recht op vergoeding van deze post vatbaar voor beslag? -/
@[artikel "6:95" 2]
def Schadepost.beslagMogelijk (p : Schadepost) : Bool := p.vermogensschade

/-- Art. 6:95 lid 2: gaat het recht onder algemene titel over, bijvoorbeeld op erfgenamen? Bij ander nadeel alleen als de gerechtigde de wederpartij had meegedeeld dat hij aanspraak op vergoeding maakt. -/
@[artikel "6:95" 2]
def Schadepost.gaatOverOpErfgenaam (p : Schadepost) (aanspraakMeegedeeld : Bool) : Bool := p.vermogensschade || aanspraakMeegedeeld

/-- **Overlijdt iemand voordat hij om smartengeld vroeg, dan krijgen zijn erfgenamen het niet; zijn verloren loon wel.** Eén mededeling is genoeg. Een schuldeiser kan op het smartengeld nooit beslag leggen. -/
theorem art6_95_lid2_erfgenaam (g : Smartengeldgrond) (m : Bool) : (Schadepost.smartengeld g).gaatOverOpErfgenaam m = m ∧ Schadepost.gederfdeWinst.gaatOverOpErfgenaam m = true ∧
    (Schadepost.smartengeld g).beslagMogelijk = false ∧ Schadepost.gederfdeWinst.beslagMogelijk = true := by cases m <;> simp [Schadepost.gaatOverOpErfgenaam, Schadepost.beslagMogelijk, Schadepost.vermogensschade]

/-! ## Oorzaak en gevolg (art. 6:98 en 6:99) -/

/-- Art. 6:98: de schade staat in zodanig verband met de gebeurtenis dat zij de schuldenaar als gevolg kan worden toegerekend. `gevolg`: zonder de gebeurtenis was zij er niet geweest; `toeTeRekenen`: het oordeel, gezien de aard van de aansprakelijkheid
en van de schade. -/
@[artikel "6:98"]
def art6_98_toegerekend (gevolg toeTeRekenen : Bool) : Bool := gevolg && toeTeRekenen

/-- Een post met zijn bedrag en het verband met de gebeurtenis (art. 6:98). -/
@[artikel "6:95" 1, artikel "6:98"]
structure Schaderegel where
  post : Schadepost
  bedrag : Nat
  gevolg : Bool := true
  toeTeRekenen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:95 lid 1 en 6:98: de schade die moet worden vergoed: elke post die de wet laat meetellen en die als gevolg is toe te rekenen. -/
@[artikel "6:95" 1, artikel "6:98"]
def teVergoedenSchade (proceskostenregels : Bool) (regels : List Schaderegel) : Nat :=
  ((regels.filter fun r => r.post.komtInAanmerking proceskostenregels && art6_98_toegerekend r.gevolg r.toeTeRekenen).map (·.bedrag)).sum

/-- **Beide drempels tellen**: een post moet in de wet staan én in voldoende verband staan. Reparatie € 800, een gemiste vlucht die te ver weg ligt € 300 en ergernis € 200: samen € 800. -/
theorem art6_98_teVerWeg : teVergoedenSchade false [⟨.geledenVerlies, 80000, true, true⟩, ⟨.geledenVerlies, 30000, true, false⟩, ⟨.overigNadeel, 20000, true, true⟩] = 80000 ∧
    teVergoedenSchade false [⟨.geledenVerlies, 80000, false, true⟩] = 0 := by decide

/-- Iemand die aansprakelijk is voor een gebeurtenis die de schade kan hebben veroorzaakt (art. 6:99). -/
@[artikel "6:99"]
structure MogelijkeVeroorzaker where
  aansprakelijkVoorGebeurtenis : Bool
  /-- De schade kan het gevolg zijn van zijn gebeurtenis. -/
  kanOorzaakZijn : Bool
  /-- Hij bewijst dat de schade niet het gevolg is van een gebeurtenis waarvoor hij aansprakelijk is. -/
  bewijstTegendeel : Bool := false
  deriving DecidableEq, Repr

/-- Hij kan een van de "twee of meer" zijn (art. 6:99). -/
def MogelijkeVeroorzaker.kandidaat (m : MogelijkeVeroorzaker) : Bool := m.aansprakelijkVoorGebeurtenis && m.kanOorzaakZijn

/-- Art. 6:99: wie moet de schade vergoeden als vaststaat dat zij door ten minste één van de gebeurtenissen is ontstaan, maar niet door welke? -/
@[artikel "6:99"]
def art6_99_aansprakelijk (eenVanDezeStaatVast : Bool) (allen : List MogelijkeVeroorzaker) (m : MogelijkeVeroorzaker) : Bool :=
  eenVanDezeStaatVast && decide (2 ≤ allen.countP (·.kandidaat)) && m.kandidaat && !m.bewijstTegendeel

/-- **Twee jagers schieten, één kogel raakt, niemand weet van wie: beiden betalen.** Kan een van hen bewijzen dat het zijn kogel niet was, dan is hij vrij. Kan de schade ook heel ergens anders van komen, dan geldt de regel niet. -/
theorem art6_99_jagers : let a : MogelijkeVeroorzaker := ⟨true, true, false⟩
    let b : MogelijkeVeroorzaker := ⟨true, true, true⟩
    art6_99_aansprakelijk true [a, a] a = true ∧ art6_99_aansprakelijk true [a, b] b = false ∧ art6_99_aansprakelijk true [a, b] a = true ∧ art6_99_aansprakelijk false [a, a] a = false ∧ art6_99_aansprakelijk true [a] a = false := by decide

/-! ## Begroten (art. 6:97, 6:100, 6:104 en 6:105) -/

/-- Art. 6:97: is de omvang niet nauwkeurig vast te stellen, dan wordt zij geschat. -/
@[artikel "6:97"]
def art6_97_omvang (nauwkeurig : Option Nat) (geschat : Nat) : Nat := nauwkeurig.getD geschat

/-- Art. 6:100: voordeel uit dezelfde gebeurtenis gaat eraf, voor zover dat redelijk is. -/
@[artikel "6:100"]
def art6_100_naVoordeel (schade voordeel : Nat) (zelfdeGebeurtenis : Bool) (redelijkDeel : Nat) : Nat := if zelfdeGebeurtenis then schade - min voordeel redelijkDeel else schade

/-- Waarop iemand aansprakelijk is, voor zover art. 6:104 daarnaar vraagt. -/
@[artikel "6:104"]
inductive Aansprakelijkheidsgrond where
  | onrechtmatigeDaad | tekortkoming
  /-- Een andere wettelijke grond, zoals zaakwaarneming (art. 6:200) of vernietiging. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 6:104: begroting op de winst of een gedeelte daarvan. `none`: dat kan hier niet. De rechter kan het doen, hij hoeft het niet. -/
@[artikel "6:104"]
def art6_104_winst (grond : Aansprakelijkheidsgrond) (gevorderd : Bool) (winst gedeelte : Nat) : Option Nat := if grond != .anders && gevorderd then some (min winst gedeelte) else none

/-- **Afdracht van winst kan meer zijn dan de schade, maar alleen als de benadeelde erom vraagt.** Bij schade die moeilijk is te bewijzen, kan de winst zo de maat zijn. -/
theorem art6_104_naastSchatting (schatting winst : Nat) : art6_97_omvang (art6_104_winst .onrechtmatigeDaad true winst winst) schatting = winst ∧
    art6_97_omvang (art6_104_winst .tekortkoming false winst winst) schatting = schatting ∧ art6_97_omvang (art6_104_winst .anders true winst winst) schatting = schatting := by
  simp [art6_97_omvang, art6_104_winst]

/-- Hoe de rechter omgaat met schade die nog moet intreden (art. 6:105 lid 1). -/
@[artikel "6:105" 1]
inductive ToekomstigeSchade where
  /-- De begroting wordt geheel of gedeeltelijk uitgesteld. -/
  | uitgesteld
  /-- Bij voorbaat, na afweging van goede en kwade kansen: een bedrag ineens. -/
  | ineens
  /-- Bij voorbaat: periodieke bedragen. `wijzigbaarVerklaard`: de uitspraak bepaalt dat zij kunnen worden gewijzigd (lid 2). -/
  | periodiek (zekerheid wijzigbaarVerklaard : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:105 lid 2: kan de rechter in eerste aanleg het bedrag later wijzigen? `nieuweOmstandigheid`: na de uitspraak, van belang voor de omvang, en bij de vaststelling niet meegerekend. -/
@[artikel "6:105" 2]
def ToekomstigeSchade.magWijzigen (t : ToekomstigeSchade) (verzoekVanPartij nieuweOmstandigheid : Bool) : Bool := match t with
  | .periodiek _ w => w && verzoekVanPartij && nieuweOmstandigheid
  | _ => false

/-- **Wie een bedrag ineens kiest, neemt het risico dat het later mee- of tegenvalt.** Ook een periodieke uitkering ligt vast als de rechter niet uitdrukkelijk heeft bepaald dat zij kan worden gewijzigd. -/
theorem art6_105_ineens (z v n : Bool) : ToekomstigeSchade.ineens.magWijzigen v n = false ∧ (ToekomstigeSchade.periodiek z false).magWijzigen v n = false ∧ (ToekomstigeSchade.periodiek z true).magWijzigen true true = true := by
  simp [ToekomstigeSchade.magWijzigen]

/-! ## Eigen schuld (art. 6:101) -/

/-- Hoe zwaar de omstandigheden aan elke kant tot de schade hebben bijgedragen. -/
@[artikel "6:101" 1, artikel "6:101" 2]
structure EigenSchuld where
  /-- Wat aan de benadeelde zelf is toe te rekenen. -/
  benadeelde : Nat := 0
  /-- Lid 2: wat is toe te rekenen aan een derde die de beschadigde zaak voor de benadeelde in zijn macht had, zoals een lener. -/
  houder : Nat := 0
  /-- Wat aan de vergoedingsplichtige is toe te rekenen. -/
  plichtige : Nat := 1
  /-- Lid 1, slot: het percentage dat de billijkheid eist wegens uiteenlopende ernst van de fouten of andere omstandigheden; `none` als zij niets anders eist. -/
  billijkheid : Option Nat := none
  deriving DecidableEq, Repr

/-- Wat voor rekening van de benadeelde komt. Het gedrag van de houder telt alleen bij schade aan de zaak die hij had. -/
@[artikel "6:101" 2]
def EigenSchuld.kantBenadeelde (e : EigenSchuld) (zaakBijHouder : Bool) : Nat := e.benadeelde + if zaakBijHouder then e.houder else 0

/-- Art. 6:101: wat er na de verdeling van de schade te vergoeden blijft, naar beneden afgerond. Is aan de kant van de benadeelde niets toe te rekenen, dan verandert er niets. -/
@[artikel "6:101" 1, artikel "6:101" 2]
def EigenSchuld.vergoeding (e : EigenSchuld) (schade : Nat) (zaakBijHouder : Bool := false) : Nat :=
  let b := e.kantBenadeelde zaakBijHouder
  if b = 0 then schade else match e.billijkheid with
    | some p => schade * min p 100 / 100
    | none => schade * e.plichtige / (b + e.plichtige)

/-- Eigen schuld maakt een vergoeding nooit hoger. -/
theorem EigenSchuld.vergoeding_hoogstens (e : EigenSchuld) (s : Nat) (z : Bool) : e.vergoeding s z ≤ s := by
  simp only [EigenSchuld.vergoeding]
  by_cases h : e.kantBenadeelde z = 0
  · simp [h]
  · simp only [ite_eq_right h]
    cases e.billijkheid with
    | some p => exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm 100]; exact Nat.mul_le_mul_left s (Nat.min_le_right p 100))
    | none =>
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm (_ + _)]
      exact Nat.mul_le_mul_left s (Nat.le_add_left _ _)

/-- **De fout van de lener telt mee voor de schade aan de geleende auto, maar niet voor de andere schade van de eigenaar.** Beiden evenveel schuld: van € 1.000 blikschade blijft € 500. De billijkheid kan alles in stand laten. -/
theorem art6_101_lid2_geleendeAuto : let e : EigenSchuld := { houder := 1 }
    e.vergoeding 100000 true = 50000 ∧ e.vergoeding 100000 false = 100000 ∧ ({ e with billijkheid := some 100 } : EigenSchuld).vergoeding 100000 true = 100000 ∧
    ({ e with billijkheid := some 0 } : EigenSchuld).vergoeding 100000 true = 0 := by decide

/-! ## Meer aansprakelijke personen (art. 6:102) -/

/-- Art. 6:102 lid 1: rust op twee of meer personen de plicht "dezelfde schade" te vergoeden, dan zijn zij hoofdelijk verbonden. `none`: deze regel geldt niet. -/
@[artikel "6:102" 1]
def art6_102_verdeling (aantal : Nat) (zelfdeSchade : Bool) : Option VerdelingAansprakelijkheid := if decide (2 ≤ aantal) && zelfdeSchade then some .hoofdelijk else none

/-- Art. 6:102 lid 1, tweede zin: ieders deel in de onderlinge verhouding: naar de mate waarin wat aan ieder is toe te rekenen bijdroeg (art. 6:101), tenzij wet of rechtshandeling anders bepaalt. -/
@[artikel "6:102" 1]
def art6_102_onderling (schade : Nat) (gewichten : List Nat) (anders : Option (List Nat) := none) : List Nat := anders.getD (evenredig schade gewichten)

/-- **Het slachtoffer kan de hele schade bij ieder halen; onderling rekenen zij af naar schuld.** Wie voor drie kwart schuld heeft, haalt bij de ander een kwart terug (art. 6:10). -/
theorem art6_102_lid1_afrekenen (s : Nat) : (art6_102_verdeling 2 true).map (·.teVorderen s 2) = some (s, 1) ∧ art6_102_verdeling 2 false = none ∧
    art6_102_onderling 100000 [3, 1] = [75000, 25000] ∧ (art6_10_bijdrage 100000 75000 25000 100000 0 false).1 = 25000 := by
  refine ⟨by simp [art6_102_verdeling, VerdelingAansprakelijkheid.teVorderen], rfl, by decide, by decide⟩

/-- Art. 6:102 lid 2: wat de benadeelde met eigen schuld van één van hen kan vragen: art. 6:101 op ieder afzonderlijk. -/
@[artikel "6:102" 2]
def art6_102_lid2_perPersoon (schade eigen gewicht : Nat) : Nat := ({ benadeelde := eigen, plichtige := gewicht } : EigenSchuld).vergoeding schade

/-- Art. 6:102 lid 2: wat hij van allen samen ten hoogste krijgt: alsof één persoon voor al hun omstandigheden aansprakelijk was. -/
@[artikel "6:102" 2]
def art6_102_lid2_totaal (schade eigen : Nat) (gewichten : List Nat) : Nat := art6_102_lid2_perPersoon schade eigen gewichten.sum

/-- **Alle drie evenveel schuld: van elk van de twee anderen kan het slachtoffer de helft vragen, van beiden samen niet alles maar twee derde.** -/
theorem art6_102_lid2_drieAutos : art6_102_lid2_perPersoon 90000 1 1 = 45000 ∧ art6_102_lid2_totaal 90000 1 [1, 1] = 60000 := by decide

/-- Eén van de aansprakelijken alleen is nooit meer verschuldigd dan zij samen. -/
theorem art6_102_lid2_onderTotaal (s e g : Nat) (gs : List Nat) (h : g ∈ gs) : art6_102_lid2_perPersoon s e g ≤ art6_102_lid2_totaal s e gs := by
  have hg : g ≤ gs.sum := by
    induction gs with
    | nil => cases h
    | cons a l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  simp only [art6_102_lid2_totaal, art6_102_lid2_perPersoon, EigenSchuld.vergoeding, EigenSchuld.kantBenadeelde, Bool.false_eq_true, ite_false, Nat.add_zero]
  split
  · exact Nat.le_refl _
  · rename_i he
    generalize gs.sum = t at hg
    have h1 : 0 < e + t := by omega
    rw [Nat.le_div_iff_mul_le h1]
    have h2 : s * g / (e + g) * (e + g) ≤ s * g := Nat.div_mul_le_self _ _
    have h3 : s * g / (e + g) ≤ s := Nat.div_le_of_le_mul (by rw [Nat.mul_comm (e + g)]; exact Nat.mul_le_mul_left s (Nat.le_add_left _ _))
    obtain ⟨k, rfl⟩ : ∃ k, t = g + k := ⟨t - g, by omega⟩
    calc s * g / (e + g) * (e + (g + k)) = s * g / (e + g) * (e + g) + s * g / (e + g) * k := by rw [← Nat.mul_add, Nat.add_assoc]
      _ ≤ s * g + s * k := Nat.add_le_add h2 (Nat.mul_le_mul_right k h3)
      _ = s * (g + k) := (Nat.mul_add _ _ _).symm

/-- Art. 6:102 lid 2, slot: is verhaal op een van hen niet ten volle mogelijk, dan kan de rechter op verlangen het tekort bij art. 6:13 mede over de benadeelde omslaan. De uitkomst begint dan met het deel van de benadeelde. -/
@[artikel "6:102" 2]
def art6_102_lid2_omslag (tekort eigen : Nat) (aandelen : List Nat) (rechterSlaatMedeOm : Bool) : List Nat := art6_13_omslag tekort (if rechterSlaatMedeOm then eigen :: aandelen else aandelen) [] false false

/-- **Gaat een van de daders failliet, dan kan ook het slachtoffer met eigen schuld in het tekort delen**, maar alleen als de rechter dat bepaalt. -/
theorem art6_102_lid2_failliet : art6_102_lid2_omslag 30000 1 [1] true = [15000, 15000] ∧ art6_102_lid2_omslag 30000 1 [1] false = [30000] := by decide

/-! ## In welke vorm (art. 6:103) -/

/-- Art. 6:103: kan de benadeelde (weer) geld verlangen? Dat is de regel. Heeft hij een andere vorm gevorderd en gekregen, zoals herstel, dan pas als de schuldenaar daaraan niet binnen redelijke termijn voldoet. -/
@[artikel "6:103"]
def art6_103_geld (andereVormToegewezen redelijkeTermijnVoorbij voldaan : Bool) : Bool := !andereVormToegewezen || (redelijkeTermijnVoorbij && !voldaan)

/-- **Wie om herstel vroeg, moet de veroorzaker eerst de tijd geven.** -/
theorem art6_103_herstel : art6_103_geld true false false = false ∧ art6_103_geld true true false = true ∧ art6_103_geld true true true = false ∧ art6_103_geld false false false = true := by decide

/-! ## Matigen en maximeren (art. 6:109 en 6:110) -/

/-- De matiging van art. 6:109. -/
@[artikel "6:109" 1, artikel "6:109" 2]
structure Matiging where
  /-- Volledige vergoeding leidt "tot kennelijk onaanvaardbare gevolgen" (oordeel). -/
  kennelijkOnaanvaardbaar : Bool
  /-- Het bedrag waarop de rechter wil uitkomen. -/
  tot : Nat
  /-- Lid 2: het bedrag waarvoor de schuldenaar verzekerd is of had moeten zijn. -/
  verzekerd : Nat := 0
  /-- Lid 3: partijen spraken af dat de rechter niet mag matigen. -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:109 lid 3: een beding in strijd met lid 1 is nietig. -/
@[artikel "6:109" 3]
def art6_109_lid3_beding (strijdMetLid1 : Bool) : Geldigheid := if strijdMetLid1 then .nietig else .geldig

/-- Art. 6:109: het gematigde bedrag, nooit lager dan de dekking. -/
@[artikel "6:109" 1, artikel "6:109" 2, artikel "6:109" 3]
def Matiging.bedrag (m : Matiging) (vergoeding : Nat) : Nat :=
  if m.kennelijkOnaanvaardbaar && !(m.uitgesloten && art6_109_lid3_beding m.uitgesloten == .geldig) then min vergoeding (max m.tot m.verzekerd) else vergoeding

/-- **Wie verzekerd is, of dat had moeten zijn, krijgt tot dat bedrag geen matiging.** -/
theorem art6_109_lid2_verzekerd (m : Matiging) (v : Nat) (h : v ≤ m.verzekerd) : m.bedrag v = v := by
  unfold Matiging.bedrag
  split
  · exact Nat.min_eq_left (Nat.le_trans h (Nat.le_max_right _ _))
  · rfl

/-- **"De rechter mag niet matigen" werkt niet**, net zo min als bij een boete (art. 6:94 lid 3). -/
theorem art6_109_lid3_uitsluiten (m : Matiging) (v : Nat) : ({ m with uitgesloten := true } : Matiging).bedrag v = ({ m with uitgesloten := false } : Matiging).bedrag v := by
  simp [Matiging.bedrag, art6_109_lid3_beding]

/-- Art. 6:110: een bij algemene maatregel van bestuur vastgesteld bedrag waarboven de aansprakelijkheid zich niet uitstrekt; `none` als er geen is. -/
@[artikel "6:110"]
def art6_110_begrensd (maximum : Option Nat) (bedrag : Nat) : Nat := maximum.elim bedrag (min bedrag)

/-! ## Alles bij elkaar -/

/-- De begroting van één vergoeding, in centen. -/
@[artikel "6:97", artikel "6:100", artikel "6:101", artikel "6:109", artikel "6:110"]
structure Schadebegroting where
  /-- Art. 6:97: de vastgestelde of geschatte omvang van alle posten die tellen. -/
  schade : Nat
  /-- Art. 6:100: het voordeel uit dezelfde gebeurtenis, voor zover verrekening redelijk is. -/
  voordeel : Nat := 0
  eigenSchuld : EigenSchuld := {}
  zaakBijHouder : Bool := false
  matiging : Option Matiging := none
  maximum : Option Nat := none
  deriving DecidableEq, Repr

/-- Wat de aansprakelijke moet betalen. Leeskeuze: eerst het voordeel eraf, dan de verdeling naar schuld, dan het wettelijke maximum en als laatste de matiging. De wet geeft de volgorde niet. -/
@[artikel "6:100", artikel "6:101", artikel "6:109", artikel "6:110"]
def Schadebegroting.vergoeding (b : Schadebegroting) : Nat :=
  let naSchuld := b.eigenSchuld.vergoeding (art6_100_naVoordeel b.schade b.voordeel true b.voordeel) b.zaakBijHouder
  let begrensd := art6_110_begrensd b.maximum naSchuld
  b.matiging.elim begrensd (·.bedrag begrensd)

private theorem Matiging.bedrag_hoogstens (m : Matiging) (v : Nat) : m.bedrag v ≤ v := by
  unfold Matiging.bedrag; split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

private theorem art6_110_hoogstens (m : Option Nat) (v : Nat) : art6_110_begrensd m v ≤ v := by
  cases m with
  | none => exact Nat.le_refl v
  | some m => exact Nat.min_le_left _ _

/-- **Wie schade lijdt, wordt er niet beter van**: de begroting is nooit hoger dan de schade min het voordeel. Alleen de winstafdracht van art. 6:104 kan daarboven komen. -/
theorem Schadebegroting.nooitMeer (b : Schadebegroting) : b.vergoeding ≤ b.schade - b.voordeel := by
  have h0 : art6_100_naVoordeel b.schade b.voordeel true b.voordeel = b.schade - b.voordeel := by simp [art6_100_naVoordeel]
  have h1 := art6_110_hoogstens b.maximum (b.eigenSchuld.vergoeding (b.schade - b.voordeel) b.zaakBijHouder)
  have h2 := Nat.le_trans h1 (EigenSchuld.vergoeding_hoogstens _ _ _)
  unfold Schadebegroting.vergoeding
  simp only [h0]
  cases b.matiging with
  | none => exact h2
  | some m => exact Nat.le_trans (m.bedrag_hoogstens _) h2

/-- **De volgorde maakt uit.** Schade € 1.000, voordeel € 200, half eigen schuld: € 400. Wie eerst deelt en dan aftrekt, komt op € 300. -/
theorem Schadebegroting.volgorde : ({ schade := 100000, voordeel := 20000, eigenSchuld := { benadeelde := 1 } } : Schadebegroting).vergoeding = 40000 ∧
    ({ benadeelde := 1 } : EigenSchuld).vergoeding 100000 - 20000 = 30000 := by decide

/-- **Eigen schuld en een maximum**: het maximum knipt af wat na de verdeling overblijft, dus € 700 maximum verlaagt een aanspraak van € 500 niet. -/
theorem Schadebegroting.maximumNaVerdeling : ({ schade := 100000, eigenSchuld := { benadeelde := 1 }, maximum := some 70000 } : Schadebegroting).vergoeding = 50000 ∧
    ({ schade := 100000, maximum := some 70000 } : Schadebegroting).vergoeding = 70000 := by decide

/-- **Met één echte kandidaat is er geen onzekerheid.** Wie voor zijn gebeurtenis niet aansprakelijk is, of wiens gebeurtenis de schade niet kan hebben veroorzaakt, telt niet als tweede (art. 6:99). -/
theorem art6_99_echteKandidaten : let a : MogelijkeVeroorzaker := ⟨true, true, false⟩
    art6_99_aansprakelijk true [a, ⟨true, false, false⟩] a = false ∧ art6_99_aansprakelijk true [a, ⟨false, true, false⟩] a = false := by decide

/-- **Ook zonder letsel kan er smartengeld zijn**, bij laster of een andere aantasting van de persoon. -/
theorem art6_106_b_elkApart : (Smartengeldgrond.aantastingPersoon false true false).recht = true ∧ (Smartengeldgrond.aantastingPersoon false false true).recht = true := by decide

/-- **Matigen kan alleen bij kennelijk onaanvaardbare gevolgen**, en dan niet verder dan de dekking: van € 10.000 naar € 1.000, of naar € 5.000 als daarvoor verzekerd is. -/
theorem art6_109_wanneer : (Matiging.mk true 100000 0 false).bedrag 1000000 = 100000 ∧ (Matiging.mk true 100000 0 true).bedrag 1000000 = 100000 ∧ (Matiging.mk true 100000 500000 false).bedrag 1000000 = 500000 ∧ (Matiging.mk false 100000 0 false).bedrag 1000000 = 1000000 := by decide

end Wetgeving.BurgerlijkWetboek
