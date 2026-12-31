import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.UitersteWil

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 4 en 5: vorm en herroeping van uiterste willen (art. 4:93–4:114)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een testament gaat via de notaris. Alleen voor kleine zaken (het codicil) en in nood kan het anders. Art. 4:99 is vervallen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De notariële wil en de bewaargeving (art. 4:93–4:96) -/

/-- Een onderhandse uiterste wil (art. 4:95 lid 1 en 2). -/
@[artikel "4:95" 1, artikel "4:95" 2]
structure OnderhandseWil where
  /-- Lid 1: de erflater kon hem lezen. -/
  erflaterKonLezen : Bool := true
  ondertekend : Bool := true
  /-- Door een ander, ook met de hand, of met een machine geschreven. -/
  nietEigenhandig : Bool := false
  bladzijden : Nat := 1
  /-- Elke bladzijde is genummerd en met de handtekening van de erflater gewaarmerkt. -/
  elkeBladzijdeGewaarmerkt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 2: moeten de bladzijden worden genummerd en gewaarmerkt? -/
@[artikel "4:95" 2]
def OnderhandseWil.waarmerkenNodig (o : OnderhandseWil) : Bool := o.nietEigenhandig && decide (1 < o.bladzijden)

/-- De verklaring dat iemand de akte van bewaargeving niet kan ondertekenen (art. 4:95 lid 5). -/
@[artikel "4:95" 5]
structure Tekenverhindering where
  oorzaakGenoemd : Bool := true
  /-- De oorzaak kwam op na het ondertekenen van de uiterste wil zelf. -/
  naTekenenVanDeWil : Bool := true
  inAkteOpgenomen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 5: vervangt de verklaring de handtekening? -/
@[artikel "4:95" 5]
def Tekenverhindering.vervangtHandtekening (t : Tekenverhindering) : Bool := t.oorzaakGenoemd && t.naTekenenVanDeWil && t.inAkteOpgenomen

/-- De akte van bewaargeving (art. 4:95 lid 3–5). -/
@[artikel "4:95" 3, artikel "4:95" 4, artikel "4:95" 5]
structure Bewaargeving where
  /-- Lid 3: de erflater stelde het stuk zelf aan de notaris ter hand. -/
  overhandigd : Bool := true
  /-- Lid 3: hij verklaarde dat het stuk zijn uiterste wil bevat. -/
  verklaardDatHetZijnWilIs : Bool := true
  /-- Lid 3: hij verklaarde dat aan de vereisten van lid 2 is voldaan. -/
  verklaardDatLid2Klopt : Bool := true
  notarisTekende : Bool := true
  erflaterTekende : Bool := true
  /-- Lid 5: de verklaring waarom hij niet kan tekenen. -/
  verhindering : Option Tekenverhindering := none
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 3: zijn het overhandigen en de beide verklaringen in orde? -/
@[artikel "4:95" 3]
def Bewaargeving.lid3InOrde (b : Bewaargeving) : Bool := b.overhandigd && b.verklaardDatHetZijnWilIs && b.verklaardDatLid2Klopt

/-- Art. 4:95 lid 4 en 5: is de akte van bewaargeving door de erflater ondertekend, of geldt zijn verklaring als handtekening? -/
@[artikel "4:95" 4, artikel "4:95" 5]
def Bewaargeving.erflaterHandtekening (b : Bewaargeving) : Bool := b.erflaterTekende || b.verhindering.any (·.vervangtHandtekening)

/-- Hoe een gewone uiterste wil is gemaakt (art. 4:94). -/
@[artikel "4:94"]
inductive Wilsakte where
  /-- `erflaterTekende`: ook als hij volgens de notariswet kon volstaan met de verklaring dat hij niet kan tekenen. -/
  | notarieel (erflaterTekende notarisTekende andereVormvoorschriften : Bool)
  /-- Onderhands en aan een notaris in bewaring gegeven. `notarisTekendeWil`: de notaris tekende de wil zelf, terwijl de akte van bewaargeving ontbreekt. -/
  | inBewaring (wil : OnderhandseWil) (akte : Option Bewaargeving) (notarisTekendeWil : Bool)
  /-- Onderhands en gewoon thuis bewaard. -/
  | thuisbewaard
  deriving DecidableEq, Repr

/-- Art. 4:93–4:95 en 4:109: is de wil geldig, vernietigbaar of nietig? Een ontbrekende handtekening maakt nietig (lid 1 en 2), elk ander vormgebrek vernietigbaar (lid 4). `samenMetAnder`: in dezelfde akte als de wil van een ander (art. 4:93). -/
@[artikel "4:93", artikel "4:94", artikel "4:95" 1, artikel "4:95" 2, artikel "4:95" 3, artikel "4:109" 1, artikel "4:109" 2, artikel "4:109" 4]
def Wilsakte.geldigheid (samenMetAnder : Bool) (w : Wilsakte) : Geldigheid := if samenMetAnder then .nietig else match w with
  | .notarieel e n v => if !e || !n then .nietig else if v then .geldig else .vernietigbaar
  | .thuisbewaard => .nietig
  | .inBewaring o akte notarisTekendeWil =>
    if !o.ondertekend || !o.erflaterKonLezen then .nietig
    else match akte with
      | none => if notarisTekendeWil then .vernietigbaar else .nietig
      | some b =>
        if !b.erflaterHandtekening then .nietig
        else if !b.notarisTekende then (if notarisTekendeWil then .vernietigbaar else .nietig)
        else if b.lid3InOrde && (!o.waarmerkenNodig || o.elkeBladzijdeGewaarmerkt) then .geldig else .vernietigbaar

/-- **Een zelfgeschreven testament in de la is niets waard**, en een testament dat een echtpaar samen in één akte maakt evenmin, ook niet bij de notaris. -/
theorem art4_93_samen (w : Wilsakte) : w.geldigheid true = .nietig ∧ Wilsakte.thuisbewaard.geldigheid false = .nietig ∧ (Wilsakte.notarieel true true true).geldigheid false = .geldig := by
  refine ⟨rfl, by decide, by decide⟩

/-- **Een geprint testament van twee bladzijden zonder nummers en handtekening op elke bladzijde is aantastbaar, een eigenhandig geschreven testament niet.** Schreef de buurman het op, dan geldt hetzelfde als voor een printer. Eén bladzijde hoeft nooit gewaarmerkt. -/
theorem art4_95_geprint : let g : OnderhandseWil := { nietEigenhandig := true, bladzijden := 2 }
    (Wilsakte.inBewaring g (some {}) false).geldigheid false = .vernietigbaar ∧ (Wilsakte.inBewaring { g with nietEigenhandig := false } (some {}) false).geldigheid false = .geldig ∧
    (Wilsakte.inBewaring { g with bladzijden := 1 } (some {}) false).geldigheid false = .geldig := by decide

/-- **Vergeet de erflater erbij te zeggen dat het zijn testament is, dan is het aantastbaar**; elk van de drie eisen van lid 3 telt. -/
theorem art4_95_lid3 (a b c : Bool) : (Wilsakte.inBewaring {} (some { overhandigd := a, verklaardDatHetZijnWilIs := b, verklaardDatLid2Klopt := c }) false).geldigheid false = (if a && b && c then .geldig else .vernietigbaar) := by
  cases a <;> cases b <;> cases c <;> decide

/-- **De notaris kan zijn eigen fout half goedmaken**: vergat hij de akte van bewaargeving maar tekende hij de wil, dan is die niet nietig maar vernietigbaar. Wie zijn hand brak nadat hij het testament had getekend, kan bij de notaris met een verklaring volstaan; was de hand toen al gebroken, dan niet. -/
theorem art4_109_akteVergeten : (Wilsakte.inBewaring {} none true).geldigheid false = .vernietigbaar ∧ (Wilsakte.inBewaring {} none false).geldigheid false = .nietig ∧
    (Wilsakte.inBewaring {} (some { erflaterTekende := false }) false).geldigheid false = .nietig ∧ (Wilsakte.inBewaring {} (some { erflaterTekende := false, verhindering := some {} }) false).geldigheid false = .geldig ∧
    (Wilsakte.inBewaring {} (some { erflaterTekende := false, verhindering := some { naTekenenVanDeWil := false } }) false).geldigheid false = .nietig ∧
    (Wilsakte.inBewaring {} (some { erflaterTekende := false, verhindering := some { inAkteOpgenomen := false } }) false).geldigheid false = .nietig ∧
    (Wilsakte.inBewaring {} (some { erflaterTekende := false, verhindering := some { oorzaakGenoemd := false } }) false).geldigheid false = .nietig := by decide

/-- Een voorwaarde die de erflater voor het openen van een gesloten stuk noemde, met de dag waarop zij werd vervuld (art. 4:95 lid 3). -/
abbrev Openingsvoorwaarde := Option Dag

/-- Art. 4:95 lid 3: mag een gesloten aangeboden stuk worden geopend? Alleen als alle voorwaarden die de erflater bij de aanbieding noemde "op de dag van zijn overlijden zijn vervuld". Later vervullen helpt niet. -/
@[artikel "4:95" 3]
def art4_95_magOpen (gesloten : Bool) (voorwaarden : List Openingsvoorwaarde) (overleden : Dag) : Bool := !gesloten || voorwaarden.all (·.any (· ≤ overleden))

/-- "Alleen openen als mijn zoon is getrouwd": trouwt hij een dag na vaders dood, dan blijft de envelop dicht. -/
theorem art4_95_trouwt (d : Dag) (v : List Openingsvoorwaarde) : art4_95_magOpen true [some d] d = true ∧ art4_95_magOpen true [some (d + 1)] d = false ∧ art4_95_magOpen true [some d, none] d = false ∧
    art4_95_magOpen true [] d = true ∧ art4_95_magOpen false v d = true := by simp [art4_95_magOpen]

/-- Wie een onderhandse wil in bewaring heeft (art. 4:95 lid 6, 4:104 lid 1 en 4:113). -/
@[artikel "4:95" 6, artikel "4:104" 1, artikel "4:113"]
inductive Wilbewaarder where
  | notaris
  /-- Een persoon van art. 4:98, 4:101 of 4:102, zoals een officier of kapitein. -/
  | noodpersoon
  deriving DecidableEq, Repr

/-- Waar de onderhandse wil blijft tot de erflater hem terugkrijgt: bij de minuten van de notaris die hem ontving (art. 4:95 lid 6), of bij het testamentenregister, waar wie hem in nood aannam hem heen stuurt (art. 4:106 lid 1). -/
@[artikel "4:95" 6, artikel "4:106" 1, artikel "4:113"]
def Wilbewaarder.bewaarplaats (b : Wilbewaarder) (teruggegeven : Bool) : Option String := if teruggegeven then none else some (match b with | .notaris => "minuten van de notaris" | .noodpersoon => "testamentenregister")

/-- De akte waaruit de teruggave blijkt (art. 4:113). -/
@[artikel "4:113"]
structure Terugnemingsakte where
  /-- Verleden ten overstaan van de notaris of persoon die de wil onder zich heeft. -/
  tenOverstaanVanBewaarder : Bool := true
  /-- Bij een noodpersoon met overeenkomstige toepassing van art. 4:103: met twee geschikte getuigen en alle handtekeningen. -/
  volgens4_103 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:113, eerste zin: kan de erflater de wil terugvorderen? "Te allen tijde", mits hij van de teruggave laat blijken bij deze akte. -/
@[artikel "4:113"]
def Wilbewaarder.moetTeruggeven (b : Wilbewaarder) (akte : Option Terugnemingsakte) : Bool := akte.any fun a => a.tenOverstaanVanBewaarder && (b == .notaris || a.volgens4_103)

/-- Art. 4:113, slot: is de wil door de teruggave herroepen? Het gevolg hangt aan de teruggave zelf; de akte dient "ter verantwoording" van wie hem teruggeeft. -/
@[artikel "4:113"]
def art4_113_herroepen (teruggegeven : Bool) (_akte : Option Terugnemingsakte) : Bool := teruggegeven

/-- **Wie zijn testament bij de notaris ophaalt, heeft het herroepen**, ook als hij het thuis zorgvuldig bewaart en ook als de notaris de akte vergat. Een kapitein geeft het pas terug bij een akte met twee getuigen. -/
theorem art4_113_ophalen (a : Option Terugnemingsakte) : art4_113_herroepen true a = true ∧ art4_113_herroepen false a = false ∧ Wilbewaarder.notaris.moetTeruggeven (some {}) = true ∧ Wilbewaarder.notaris.moetTeruggeven none = false ∧
    Wilbewaarder.noodpersoon.moetTeruggeven (some {}) = false ∧ Wilbewaarder.noodpersoon.moetTeruggeven (some { volgens4_103 := true }) = true ∧ Wilbewaarder.notaris.bewaarplaats true = none ∧ Wilbewaarder.notaris.bewaarplaats false = some "minuten van de notaris" := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Op welke grond iemand de echtheid van een in bewaring gegeven wil bestrijdt (art. 4:96 en 4:104 lid 3). -/
@[artikel "4:96", artikel "4:104" 3]
inductive Echtheidsbetwisting where
  | nietEigenhandigOndertekend
  | nietEigenhandigGeschreven
  | bladzijdenNietGewaarmerkt
  deriving DecidableEq, Repr

/-- Art. 4:96: van welke feiten de rechter uitgaat. De bewijslast rust op wie de geldigheid bestrijdt: zonder bewijs blijft de wil zoals hij zich voordoet. Wat een bewezen feit betekent, volgt uit art. 4:95 en 4:109 (`Wilsakte.geldigheid`). Bij een onderhandse wil in nood regelt art. 4:104 lid 3 dit alleen
voor de ondertekening (`Echtheidsbetwisting.bewijslastInNood`). -/
@[artikel "4:96", artikel "4:104" 3]
def OnderhandseWil.naBetwisting (o : OnderhandseWil) (b : Echtheidsbetwisting) (bewezen : Bool) : OnderhandseWil :=
  if !bewezen then o else match b with
    | .nietEigenhandigOndertekend => { o with ondertekend := false }
    | .nietEigenhandigGeschreven => { o with nietEigenhandig := true }
    | .bladzijdenNietGewaarmerkt => { o with elkeBladzijdeGewaarmerkt := false }

/-- Art. 4:104 lid 3: legt de wet ook bij een wil in nood de bewijslast bij wie deze grond aanvoert? -/
@[artikel "4:104" 3]
def Echtheidsbetwisting.bewijslastInNood (e : Echtheidsbetwisting) : Bool := e == .nietEigenhandigOndertekend

/-- Alleen voor de handtekening is de regel in nood dezelfde als bij de notaris. -/
theorem art4_104_lid3_handtekening (e : Echtheidsbetwisting) : e.bewijslastInNood = true ↔ e = .nietEigenhandigOndertekend := by cases e <;> decide

/-- **Twijfel over de handtekening is niet genoeg**: wie de wil bestrijdt, moet bewijzen dat zij vals is; dan is de wil nietig. Bewijst hij dat vader het niet zelf schreef, dan maakt dat bij één bladzijde niets uit en bij twee zonder waarmerk is de wil vernietigbaar. -/
theorem art4_96_twijfel (o : OnderhandseWil) (b : Echtheidsbetwisting) : o.naBetwisting b false = o ∧
    (Wilsakte.inBewaring (({} : OnderhandseWil).naBetwisting .nietEigenhandigOndertekend true) (some {}) false).geldigheid false = .nietig ∧
    (Wilsakte.inBewaring (({} : OnderhandseWil).naBetwisting .nietEigenhandigGeschreven true) (some {}) false).geldigheid false = .geldig ∧
    (Wilsakte.inBewaring (({ bladzijden := 2 } : OnderhandseWil).naBetwisting .nietEigenhandigGeschreven true) (some {}) false).geldigheid false = .vernietigbaar ∧
    (Wilsakte.inBewaring (({ nietEigenhandig := true, bladzijden := 2, elkeBladzijdeGewaarmerkt := true } : OnderhandseWil).naBetwisting .bladzijdenNietGewaarmerkt true) (some {}) false).geldigheid false = .vernietigbaar :=
  ⟨rfl, by decide, by decide, by decide, by decide⟩

/-! ## Het codicil (art. 4:97) -/

/-- Wat iemand in een codicil wil regelen (art. 4:97). -/
@[artikel "4:97"]
inductive Codicilinhoud where
  /-- a 1°: legaat van kleren, lijfstoebehoren en bepaalde lijfsieraden. -/
  | klerenOfSieraden
  /-- a 2°: legaat van bepaalde zaken uit de inboedel of bepaalde boeken. -/
  | inboedelOfBoeken
  /-- b: dat zulke goederen buiten een huwelijksgemeenschap vallen. -/
  | uitsluitingsclausule
  /-- c: wie persoonlijkheidsrechten uitoefent (Auteurswet en Wet op de naburige rechten). -/
  | persoonlijkheidsrechten
  /-- Al het andere: geld, een huis, een erfgenaam. -/
  | anders
  deriving DecidableEq, Repr

/-- Hoe het stuk eruitziet (art. 4:97). -/
@[artikel "4:97", artikel "4:93"]
structure Codicil where
  /-- Door de erflater geheel met de hand geschreven. -/
  geheelMetDeHand : Bool := true
  gedagtekend : Bool := true
  ondertekend : Bool := true
  /-- In één stuk met de wil van een ander (art. 4:93). -/
  samenMetAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:97 met 4:93, 4:94 en 4:109: is de beschikking in een codicil geldig, vernietigbaar of nietig? Zonder handtekening nietig (art. 4:109 lid 1); alleen zonder dagtekening vernietigbaar (lid 4). Leeskeuze: een getypt stuk is geen codicil, zodat art. 4:94 geldt en het nietig is. -/
@[artikel "4:97", artikel "4:93", artikel "4:94", artikel "4:109" 1, artikel "4:109" 4]
def Codicil.geldigheid (c : Codicil) (i : Codicilinhoud) : Geldigheid :=
  if i == .anders || !c.geheelMetDeHand || !c.ondertekend || c.samenMetAnder then .nietig else if c.gedagtekend then .geldig else .vernietigbaar

vereist Auteurswet art "25" lid 2 voor Codicil.geldigheid omdat "wie de maker aanwijst, oefent na zijn dood de persoonlijkheidsrechten uit"
vereist Auteurswet art "25" lid 4 voor Codicil.geldigheid omdat "de aangewezene mag ook wijzigingen in het werk aanbrengen"
vereist WetOpDeNaburigeRechten art "5" lid 2 voor Codicil.geldigheid omdat "hetzelfde voor de rechten van een uitvoerende kunstenaar"

/-- **Oma kan met een briefje haar ring nalaten, maar geen € 500**, en een getypt of niet ondertekend briefje werkt nooit. Vergat zij alleen de datum, dan geldt het tot iemand het vernietigt. -/
theorem art4_97_ring (i : Codicilinhoud) (c : Codicil) : ({} : Codicil).geldigheid .klerenOfSieraden = .geldig ∧ c.geldigheid .anders = .nietig ∧ { c with geheelMetDeHand := false }.geldigheid i = .nietig ∧
    { c with ondertekend := false }.geldigheid i = .nietig ∧ { c with samenMetAnder := true }.geldigheid i = .nietig ∧ ({ gedagtekend := false } : Codicil).geldigheid .inboedelOfBoeken = .vernietigbaar := by
  refine ⟨by decide, by simp [Codicil.geldigheid], by simp [Codicil.geldigheid], by simp [Codicil.geldigheid], by simp [Codicil.geldigheid], by decide⟩

/-! ## Testamenten in nood (art. 4:98–4:108) -/

/-- De situatie waarin een noodtestament kan (art. 4:98, 4:101 en 4:102). -/
@[artikel "4:98" 1, artikel "4:98" 2, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
inductive Noodsituatie where
  /-- Art. 4:98 lid 1: een militair of ander lid van de krijgsmacht tijdens oorlog of burgeroorlog. -/
  | oorlog (krijgsgevangen : Bool)
  /-- Art. 4:98 lid 2: lid van een deel van de krijgsmacht dat is aangewezen voor een expeditie (a), de strijd tegen een vijandelijke macht (b), de onzijdigheid van de Staat (c), zelfverdediging of de internationale orde en veiligheid (d), of een oproer (e). -/
  | aangewezenKrijgsmacht (krijgsgevangen : Bool)
  /-- Art. 4:101: op reis aan boord van een zeeschip of luchtvaartuig. `gezagvoerderOfEersteOfficier`: een van beiden is er. -/
  | aanBoord (gezagvoerderOfEersteOfficier : Bool)
  /-- Art. 4:102: het gewone verkeer met notaris en consul is verboden of verbroken door een ramp, crisis, gevecht, besmettelijke ziekte of iets anders buitengewoons. -/
  | afgesneden
  deriving DecidableEq, Repr

/-- Voor wie een noodtestament wordt gemaakt. -/
@[artikel "4:98" 1, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
inductive Noodambtenaar where
  | officierKrijgsmacht
  | onderofficier
  | gezagvoerderOfEersteOfficier
  /-- Wie de plaats van gezagvoerder en eerste officier vervult. -/
  | plaatsvervangerAanBoord
  | consulairAmbtenaar
  | burgemeesterSecretarisOfWethouder
  | kandidaatNotaris
  | advocaat
  | officierBrandweer
  | aangewezenAmbtenaar
  /-- Een ander, zoals een huisarts of een pastoor. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:98, 4:101 en 4:102: is deze persoon in deze situatie bevoegd? Aan boord een plaatsvervanger alleen "bij gebreke van" gezagvoerder en eerste officier, dus als geen van beiden er is. -/
@[artikel "4:98" 1, artikel "4:98" 2, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
def Noodsituatie.bevoegd (n : Noodsituatie) (a : Noodambtenaar) : Bool := match n with
  | .oorlog gevangen | .aangewezenKrijgsmacht gevangen => a == .officierKrijgsmacht || (gevangen && a == .onderofficier)
  | .aanBoord eenVanBeiden => (eenVanBeiden && a == .gezagvoerderOfEersteOfficier) || (!eenVanBeiden && a == .plaatsvervangerAanBoord)
  | .afgesneden => a != .onderofficier && a != .gezagvoerderOfEersteOfficier && a != .plaatsvervangerAanBoord && a != .ander

vereist BesluitBevoegdeAmbtenaarNoodtestament art "1" voor Noodsituatie.bevoegd omdat "welke ambtenaar de minister bevoegd heeft verklaard (art. 4:102)"

/-- **Is een dorp door een ramp van elke notaris afgesneden, dan kan de burgemeester of een advocaat een testament opnemen, een huisarts niet**: die staat niet in de lijst. In krijgsgevangenschap is een sergeant genoeg, ook buiten een oorlog. -/
theorem art4_102_burgemeester (b : Bool) : Noodsituatie.afgesneden.bevoegd .burgemeesterSecretarisOfWethouder = true ∧ Noodsituatie.afgesneden.bevoegd .advocaat = true ∧ Noodsituatie.afgesneden.bevoegd .ander = false ∧
    (Noodsituatie.oorlog true).bevoegd .onderofficier = true ∧ (Noodsituatie.oorlog false).bevoegd .onderofficier = false ∧ (Noodsituatie.aangewezenKrijgsmacht true).bevoegd .onderofficier = true ∧
    (Noodsituatie.aangewezenKrijgsmacht false).bevoegd .onderofficier = false ∧ (Noodsituatie.aanBoord b).bevoegd .officierKrijgsmacht = false := by cases b <;> decide

/-- **De tweede stuurman kan pas een testament opnemen als kapitein en eerste stuurman er allebei niet zijn.** -/
theorem art4_101_plaatsvervanger : (Noodsituatie.aanBoord true).bevoegd .plaatsvervangerAanBoord = false ∧ (Noodsituatie.aanBoord false).bevoegd .plaatsvervangerAanBoord = true ∧ (Noodsituatie.aanBoord true).bevoegd .gezagvoerderOfEersteOfficier = true := by decide

/-- Art. 4:98 lid 4: mag de officier meewerken als de erflater ook naar een notaris of consul kon? Nee, maar het testament blijft geldig als hij het toch doet. Hetzelfde bij bewaargeving (art. 4:104 lid 2). -/
@[artikel "4:98" 4, artikel "4:104" 2]
def art4_98_lid4 (kanNaarNotarisOfConsul : Bool) : Bool × Geldigheid := (!kanNaarNotarisOfConsul, .geldig)

/-- **De officier die het niet had mogen doen, maakt het testament niet slechter.** -/
theorem art4_98_ordevoorschrift (b : Bool) : (art4_98_lid4 b).2 = .geldig ∧ (art4_98_lid4 true).1 = false ∧ (art4_98_lid4 false).1 = true := ⟨rfl, rfl, rfl⟩

/-- Art. 4:100: bestaat de mogelijkheid van art. 4:98 nog? Zij eindigt pas als de Koning het einde van de oorlog heeft vastgesteld (lid 1), of het einde van de aanwijzing volgens een algemene maatregel van bestuur is bekendgemaakt (lid 2). -/
@[artikel "4:100" 1, artikel "4:100" 2, artikel "4:104" 2]
def art4_100_bestaatNog (eindeVastgesteldOfBekendgemaakt : Option Dag) (op : Dag) : Bool := !eindeVastgesteldOfBekendgemaakt.any (· ≤ op)

vereist BesluitBeeindigingMilitairNoodtestament art "1" voor art4_100_bestaatNog omdat "hoe het einde van een aanwijzing wordt bekendgemaakt (art. 4:100 lid 2)"

/-- Een getuige (art. 4:103 lid 2). -/
@[artikel "4:103" 2]
structure Testamentgetuige where
  meerderjarig : Bool
  verstaatTaal : Bool := true
  /-- Militair, of bezig een ramp of crisis te bestrijden. -/
  militairOfHulpverlener : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:103 lid 2: mag hij getuige zijn? Aan boord (art. 4:101) moet hij altijd meerderjarig zijn. -/
@[artikel "4:103" 2]
def Testamentgetuige.geschikt (g : Testamentgetuige) (n : Noodsituatie) : Bool := g.verstaatTaal && (g.meerderjarig || (g.militairOfHulpverlener && match n with
  | .aanBoord _ => false
  | _ => true))

/-- Of iemand een noodakte ondertekende (art. 4:103 lid 1 en 3). -/
@[artikel "4:103" 1, artikel "4:103" 3]
inductive Noodhandtekening where
  | getekend
  /-- Hij verklaarde niet te kunnen tekenen door onkunde of een andere met name genoemde oorzaak; `inAkte`: dat staat in de akte. -/
  | verklaring (oorzaakGenoemd inAkte : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 4:103 lid 3: geldt het als ondertekening? -/
@[artikel "4:103" 3]
def Noodhandtekening.voldoet : Noodhandtekening → Bool
  | .getekend => true
  | .verklaring o a => o && a
  | .geen => false

/-- De akte van een noodtestament, of van de bewaargeving van een onderhandse wil in nood (art. 4:103 en 4:104 lid 1). -/
@[artikel "4:103" 1, artikel "4:103" 3, artikel "4:104" 1]
structure Noodakte where
  situatie : Noodsituatie
  ambtenaar : Noodambtenaar
  /-- Elke aanwezige getuige met zijn ondertekening. -/
  getuigen : List (Testamentgetuige × Noodhandtekening)
  erflater : Noodhandtekening := .getekend
  ambtenaarTekende : Bool := true
  /-- Op behoorlijke wijze op schrift gesteld; bij bewaargeving: onmiddellijk opgemaakt. -/
  naarBehorenOpgemaakt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:103 lid 1 en 2: zijn er twee geschikte getuigen die tekenden, en is de akte naar behoren opgemaakt? Ontbreekt dit, dan is de wil vernietigbaar (art. 4:109 lid 4). -/
@[artikel "4:103" 1, artikel "4:103" 2, artikel "4:104" 1]
def Noodakte.vormInOrde (a : Noodakte) : Bool := decide (2 ≤ (a.getuigen.filter fun g => g.1.geschikt a.situatie && g.2.voldoet).length) && a.naarBehorenOpgemaakt

/-- Een noodtestament (art. 4:103). -/
@[artikel "4:103" 1, artikel "4:93"]
structure Noodtestament where
  akte : Noodakte
  /-- De omstandigheden van het artikel deden zich echt voor. -/
  omstandighedenJuist : Bool := true
  /-- Twee of meer personen maakten bij deze akte hun wil (art. 4:93). -/
  samenMetAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:93, 4:103, 4:108 en 4:109 lid 1, 3 en 4: hoe het noodtestament ervoor staat toen het werd gemaakt. `binnenZesMaanden`: de erflater overleed binnen zes maanden nadat hij het maakte; dan is een wil onder de verkeerde omstandigheden niet nietig maar vernietigbaar. Het tijdsverloop van
art. 4:107 komt erbij in `Noodtestament.geldigheidNa`. -/
@[artikel "4:93", artikel "4:103" 1, artikel "4:103" 2, artikel "4:103" 3, artikel "4:108", artikel "4:109" 1, artikel "4:109" 3, artikel "4:109" 4]
def Noodtestament.geldigheid (t : Noodtestament) (binnenZesMaanden : Bool) : Geldigheid :=
  if t.samenMetAnder || !t.akte.erflater.voldoet || !t.akte.ambtenaarTekende || !t.akte.situatie.bevoegd t.akte.ambtenaar then .nietig
  else if !t.omstandighedenJuist then (if binnenZesMaanden then .vernietigbaar else .nietig)
  else if t.akte.vormInOrde then .geldig else .vernietigbaar

/-- **Een soldaat van zeventien mag bij een testament te velde getuige zijn, een passagier van zeventien op zee niet.** Met één goede getuige is het testament niet nietig maar aantastbaar. -/
theorem art4_103_zeventien : let jong : Testamentgetuige × Noodhandtekening := ({ meerderjarig := false, militairOfHulpverlener := true }, .getekend)
    ({ akte := { situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [jong, jong] } } : Noodtestament).geldigheid false = .geldig ∧
    ({ akte := { situatie := .aanBoord true, ambtenaar := .gezagvoerderOfEersteOfficier, getuigen := [jong, jong] } } : Noodtestament).geldigheid false = .vernietigbaar ∧
    ({ akte := { situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [jong] } } : Noodtestament).geldigheid false = .vernietigbaar := by decide

/-- **Twee soldaten kunnen niet samen één testament bij hun officier maken**, en een testament dat alleen is uitgesproken en niet behoorlijk op schrift staat, is aantastbaar. Een gewonde die niet kan tekenen, moet zeggen waarom, en dat moet in de akte staan. -/
theorem art4_103_soldaten : let g : Testamentgetuige × Noodhandtekening := ({ meerderjarig := true }, .getekend)
    let a : Noodakte := { situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [g, g] }
    ({ akte := a, samenMetAnder := true } : Noodtestament).geldigheid false = .nietig ∧ ({ akte := { a with naarBehorenOpgemaakt := false } } : Noodtestament).geldigheid false = .vernietigbaar ∧
    ({ akte := { a with erflater := .verklaring true true } } : Noodtestament).geldigheid false = .geldig ∧ ({ akte := { a with erflater := .verklaring true false } } : Noodtestament).geldigheid false = .nietig ∧
    ({ akte := { a with erflater := .verklaring false true } } : Noodtestament).geldigheid false = .nietig ∧ ({ akte := { a with getuigen := [g, (g.1, .geen)] } } : Noodtestament).geldigheid false = .vernietigbaar := by decide

/-- **Wie ten onrechte dacht dat er geen notaris te bereiken was, heeft een testament dat alleen telt als hij kort daarna sterft**, en dan nog kan het worden vernietigd. -/
theorem art4_108_vergissing (g : List (Testamentgetuige × Noodhandtekening)) : let t : Noodtestament := { akte := { situatie := .afgesneden, ambtenaar := .advocaat, getuigen := g }, omstandighedenJuist := false }
    t.geldigheid true = .vernietigbaar ∧ t.geldigheid false = .nietig := ⟨rfl, rfl⟩

/-- Een onderhandse wil in nood (art. 4:104 en 4:105). -/
@[artikel "4:104" 1, artikel "4:105", artikel "4:93"]
structure OnderhandsInNood where
  wil : OnderhandseWil := {}
  /-- Twee of meer personen maakten bij dit stuk hun wil (art. 4:93). -/
  samenMetAnder : Bool := false
  /-- Een van de gevallen van art. 4:98, 4:101 en 4:102 deed zich echt voor. -/
  omstandighedenJuist : Bool := true
  /-- De akte van bewaargeving (art. 4:104 lid 1); `none`: niet in bewaring gegeven, of zonder akte. -/
  bewaargeving : Option Noodakte := none
  /-- Wie de wil aannam, tekende de wil zelf, terwijl de akte van bewaargeving ontbreekt; hij was bevoegd (art. 4:109 lid 2, slot, en lid 3). -/
  bevoegdeTekendeWil : Bool := false
  gedagtekend : Bool := false
  /-- Hij had redelijkerwijs alsnog een gewone of een noodwil kunnen maken (art. 4:105). -/
  hadAndersGekund : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:105: redt de dagtekening een wil die niet volgens de wet in bewaring is gegeven? Alleen in een echt noodgeval, en niet als hij het nog goed had kunnen doen. -/
@[artikel "4:105"]
def OnderhandsInNood.dagtekeningRedt (o : OnderhandsInNood) : Bool := o.gedagtekend && o.omstandighedenJuist && !o.hadAndersGekund

/-- Art. 4:93, 4:95 lid 1 en 2, 4:104, 4:105, 4:108 en 4:109: hoe de wil ervoor staat. Leeskeuze: wat art. 4:95 lid 1 en 2 in het algemeen over een onderhandse uiterste wil zegt (kunnen lezen, waarmerken), geldt ook in nood. -/
@[artikel "4:93", artikel "4:95" 1, artikel "4:95" 2, artikel "4:104" 1, artikel "4:105", artikel "4:108", artikel "4:109" 1, artikel "4:109" 2, artikel "4:109" 3, artikel "4:109" 4]
def OnderhandsInNood.geldigheid (o : OnderhandsInNood) (binnenZesMaanden : Bool) : Geldigheid :=
  let gewaarmerkt := !o.wil.waarmerkenNodig || o.wil.elkeBladzijdeGewaarmerkt
  let onderVerkeerdeOmstandigheden : Geldigheid := if binnenZesMaanden then .vernietigbaar else .nietig
  if o.samenMetAnder || !o.wil.ondertekend || !o.wil.erflaterKonLezen then .nietig
  else if o.dagtekeningRedt then (if gewaarmerkt then .geldig else .vernietigbaar)
  else match o.bewaargeving with
    | none => if !o.bevoegdeTekendeWil then .nietig else if o.omstandighedenJuist then .vernietigbaar else onderVerkeerdeOmstandigheden
    | some a =>
      if !a.erflater.voldoet then .nietig
      else if (!a.ambtenaarTekende || !a.situatie.bevoegd a.ambtenaar) && !o.bevoegdeTekendeWil then .nietig
      else if !o.omstandighedenJuist then onderVerkeerdeOmstandigheden
      else if a.ambtenaarTekende && a.situatie.bevoegd a.ambtenaar && a.vormInOrde && gewaarmerkt then .geldig else .vernietigbaar

/-- **Een gedateerd briefje van iemand die op een afgesloten eiland sterft, kan een volledig testament zijn.** Dat kan nergens anders: thuis geldt zo'n briefje alleen voor kleren en spullen, ook als hij plotseling stierf. -/
theorem art4_105_briefje (b : Bool) : ({ gedagtekend := true } : OnderhandsInNood).geldigheid b = .geldig ∧ ({} : OnderhandsInNood).geldigheid b = .nietig ∧ ({ gedagtekend := true, hadAndersGekund := true } : OnderhandsInNood).geldigheid b = .nietig ∧
    ({ gedagtekend := true, omstandighedenJuist := false } : OnderhandsInNood).geldigheid b = .nietig ∧ ({ gedagtekend := true, samenMetAnder := true } : OnderhandsInNood).geldigheid b = .nietig ∧ Wilsakte.thuisbewaard.geldigheid false = .nietig := by
  cases b <;> decide

/-- **Wie zijn eigen testament bij de officier inlevert, heeft een akte en twee getuigen nodig.** Met één getuige is het aantastbaar, zonder akte niets waard, en tekende de officier alleen het testament zelf, dan is het vernietigbaar. Was er geen nood, dan telt het alleen als hij binnen zes maanden sterft. -/
theorem art4_104_officier : let g : Testamentgetuige × Noodhandtekening := ({ meerderjarig := true }, .getekend)
    let a : Noodakte := { situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [g, g] }
    let o : OnderhandsInNood := { bewaargeving := some a }
    o.geldigheid false = .geldig ∧ { o with bewaargeving := some { a with getuigen := [g] } }.geldigheid false = .vernietigbaar ∧ { o with bewaargeving := some { a with ambtenaar := .ander } }.geldigheid false = .nietig ∧
    { o with bewaargeving := some { a with naarBehorenOpgemaakt := false } }.geldigheid false = .vernietigbaar ∧ { o with bewaargeving := none, bevoegdeTekendeWil := true }.geldigheid false = .vernietigbaar ∧
    { o with bewaargeving := some { a with ambtenaarTekende := false }, bevoegdeTekendeWil := true }.geldigheid false = .vernietigbaar ∧ { o with bewaargeving := some { a with ambtenaarTekende := false } }.geldigheid false = .nietig ∧
    { o with omstandighedenJuist := false }.geldigheid true = .vernietigbaar ∧ { o with omstandighedenJuist := false }.geldigheid false = .nietig ∧ { o with wil := { erflaterKonLezen := false } }.geldigheid false = .nietig ∧
    { o with bewaargeving := some { a with erflater := .geen } }.geldigheid false = .nietig ∧ { o with wil := { nietEigenhandig := true, bladzijden := 2 } }.geldigheid false = .vernietigbaar := by decide

/-- Een akte die iemand onder zich heeft (art. 4:106). -/
@[artikel "4:106" 1, artikel "4:106" 2]
structure Bewaardeakte where
  /-- Een akte van uiterste wil, bewaargeving of terugneming als bedoeld in art. 4:98, 4:100 tot en met 4:105 en 4:113. -/
  bedoeldInLid1 : Bool
  /-- Lid 2: opgemaakt door of ten overstaan van een volgens de gewone regels bevoegde notaris of consul, of door dezen in bewaring genomen. -/
  vanGewoneNotarisOfConsul : Bool
  deriving DecidableEq, Repr

/-- Art. 4:106: moet wie deze akte onder zich heeft, haar naar het testamentenregister sturen? -/
@[artikel "4:106" 1, artikel "4:106" 2]
def Bewaardeakte.moetWordenOpgestuurd (a : Bewaardeakte) : Bool := a.bedoeldInLid1 && !a.vanGewoneNotarisOfConsul

/-- Art. 4:106 lid 1: is aan de plicht voldaan? Opsturen moet "zo spoedig mogelijk in gesloten omslag". -/
@[artikel "4:106" 1]
def Bewaardeakte.plichtNagekomen (a : Bewaardeakte) (opgestuurd zoSpoedigMogelijk geslotenOmslag : Bool) : Bool := !a.moetWordenOpgestuurd || (opgestuurd && zoSpoedigMogelijk && geslotenOmslag)

/-- **Het testament dat een kapitein opnam, moet zo snel mogelijk naar het register**, en in een dichte envelop. Wat de notaris zelf opmaakte, hoeft hij volgens dit artikel niet op te sturen. -/
theorem art4_106_kapitein (o s g : Bool) : (Bewaardeakte.mk true false).moetWordenOpgestuurd = true ∧ (Bewaardeakte.mk true true).plichtNagekomen o s g = true ∧ (Bewaardeakte.mk true false).plichtNagekomen o s false = false ∧
    (Bewaardeakte.mk true false).plichtNagekomen o false g = false ∧ (Bewaardeakte.mk true false).plichtNagekomen false s g = false ∧ (Bewaardeakte.mk true false).plichtNagekomen true true true = true := by cases o <;> cases s <;> cases g <;> decide

/-- Art. 4:107: de laatste dag waarop het overlijden de noodwil nog onaantastbaar laat: zes maanden na het einde van de mogelijkheid, en "telkens" een maand langer als hij in de laatst verstreken maand geen wil kon maken. `verhinderd`: of hij verhinderd was in de zesde maand, in de zevende, enzovoort; bij de eerste
maand waarin hij het wel kon, stopt de verlenging. -/
@[artikel "4:107" 1, artikel "4:107" 2]
def art4_107_houdbaarTot (mogelijkheidGeeindigd : Dag) (verhinderd : List Bool) : Dag := maandenLater mogelijkheidGeeindigd (6 + (verhinderd.takeWhile id).length)

/-- Art. 4:107 lid 1: is de noodwil door tijdsverloop vernietigbaar geworden? `mogelijkheidGeeindigd`: wanneer "voor hem" de mogelijkheid eindigde om op zo'n wijze te testeren; `none`: die is er nog. -/
@[artikel "4:107" 1]
def art4_107_vernietigbaar (mogelijkheidGeeindigd : Option Dag) (verhinderd : List Bool) (overleden : Dag) : Bool := mogelijkheidGeeindigd.any fun e => decide (art4_107_houdbaarTot e verhinderd < overleden)

/-- **Wie de ramp overleeft, moet binnen een half jaar alsnog naar de notaris.** Zolang hij zelf nog afgesneden is, loopt er niets; wie het eiland verlaat, moet wel op tijd zijn, ook als het nog afgesloten blijft. Bij oorlog beslist de Koning wanneer die over is. Lag hij in de laatste maand in coma, dan
krijgt hij er een maand bij; ziekte in een eerdere maand telt niet. -/
theorem art4_107_halfJaar : let e := Datum.nr ⟨2026, 1, 1⟩
    art4_107_vernietigbaar (some e) [] (Datum.nr ⟨2026, 7, 2⟩) = true ∧ art4_107_vernietigbaar (some e) [true] (Datum.nr ⟨2026, 7, 2⟩) = false ∧ art4_107_vernietigbaar (some e) [true] (Datum.nr ⟨2026, 8, 2⟩) = true ∧
    art4_107_vernietigbaar (some e) [false, true] (Datum.nr ⟨2026, 7, 2⟩) = true ∧ (∀ d, art4_107_vernietigbaar none [] d = false ∧ art4_100_bestaatNog none d = true) ∧ art4_100_bestaatNog (some 10) 10 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun d => ⟨rfl, rfl⟩, by decide⟩

/-- Wat er na het maken van een noodwil gebeurde (art. 4:107 en 4:108). -/
@[artikel "4:107" 1, artikel "4:107" 2, artikel "4:108"]
structure Noodwilverloop where
  gemaakt : Dag
  overleden : Dag
  mogelijkheidGeeindigd : Option Dag := none
  verhinderd : List Bool := []
  deriving DecidableEq, Repr

/-- Art. 4:108: overleed hij binnen zes maanden nadat hij de wil maakte? -/
@[artikel "4:108"]
def Noodwilverloop.binnenZesMaanden (v : Noodwilverloop) : Bool := decide (v.overleden ≤ maandenLater v.gemaakt 6)

/-- Art. 4:107 lid 1: het tijdsverloop maakt een geldige noodwil vernietigbaar; een nietige blijft nietig. -/
@[artikel "4:107" 1]
def Noodwilverloop.gevolg (v : Noodwilverloop) (g : Geldigheid) : Geldigheid := if g == .geldig && art4_107_vernietigbaar v.mogelijkheidGeeindigd v.verhinderd v.overleden then .vernietigbaar else g

/-- Art. 4:103, 4:107 en 4:108: hoe het noodtestament er bij het overlijden voor staat. -/
@[artikel "4:107" 1, artikel "4:108"]
def Noodtestament.geldigheidNa (t : Noodtestament) (v : Noodwilverloop) : Geldigheid := v.gevolg (t.geldigheid v.binnenZesMaanden)

/-- Hetzelfde voor een onderhandse wil. Art. 4:107 noemt "de artikelen 98 en 100 tot en met 104": de wil die alleen door zijn dagtekening van art. 4:105 geldt, valt er niet onder. -/
@[artikel "4:105", artikel "4:107" 1, artikel "4:108"]
def OnderhandsInNood.geldigheidNa (o : OnderhandsInNood) (v : Noodwilverloop) : Geldigheid :=
  let g := o.geldigheid v.binnenZesMaanden
  if { o with gedagtekend := false }.geldigheid v.binnenZesMaanden == .geldig then v.gevolg g else g

/-- **Een testament te velde is na een jaar vrede aantastbaar**; stierf de soldaat binnen het half jaar, dan niet. Een gedateerd briefje uit de noodtijd dat nooit in bewaring is gegeven, veroudert volgens de tekst niet, maar geldt alleen als hij het echt niet meer beter kon doen. -/
theorem art4_107_soldaat : let g : Testamentgetuige × Noodhandtekening := ({ meerderjarig := true }, .getekend)
    let t : Noodtestament := { akte := { situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [g, g] } }
    let v : Noodwilverloop := { gemaakt := Datum.nr ⟨2025, 6, 1⟩, overleden := Datum.nr ⟨2027, 1, 1⟩, mogelijkheidGeeindigd := some (Datum.nr ⟨2026, 1, 1⟩) }
    t.geldigheidNa v = .vernietigbaar ∧ t.geldigheidNa { v with overleden := Datum.nr ⟨2026, 7, 1⟩ } = .geldig ∧ ({ gedagtekend := true } : OnderhandsInNood).geldigheidNa v = .geldig ∧
    ({ bewaargeving := some t.akte } : OnderhandsInNood).geldigheidNa v = .vernietigbaar ∧ { t with omstandighedenJuist := false }.geldigheidNa { v with overleden := Datum.nr ⟨2025, 12, 1⟩ } = .vernietigbaar ∧
    { t with omstandighedenJuist := false }.geldigheidNa { v with overleden := Datum.nr ⟨2025, 12, 2⟩ } = .nietig := by decide +kernel

/-- Art. 4:110: art. 4:54 geldt ook voor het vernietigen van een hele uiterste wil, bijvoorbeeld wegens een vormgebrek: de termijnen, de kennis van een rechtsvoorganger (`voorganger`) en het verweer dat altijd nog kan. -/
@[artikel "4:110"]
def art4_110_opTijd (k voorganger : Testamentkennis) (weg : Vernietigingsweg) (op : Dag) : Bool := k.opTijd weg op && (weg == .verweer || (k.laatsteDagMetVoorganger voorganger).all (op ≤ ·))

/-- **Na drie jaar kan niemand een testament dat door een vormfout vernietigbaar is, nog zelf aantasten**, ook als hij de fout toen pas ontdekte. Vraagt een legataris daarna om zijn legaat, dan kan de erfgenaam haar nog wel als verweer gebruiken. Is het testament nietig, dan is er niets te vernietigen en speelt
deze termijn niet. -/
theorem art4_110_vormfout : let d := some (Datum.nr ⟨2020, 1, 1⟩); let k : Testamentkennis := { dood := d, uitersteWil := d, vernietigingsgrond := some (Datum.nr ⟨2024, 1, 1⟩) }
    art4_110_opTijd k {} (.vordering { partijen := true }) (Datum.nr ⟨2023, 1, 1⟩) = true ∧ art4_110_opTijd k {} (.vordering { partijen := true }) (Datum.nr ⟨2023, 1, 2⟩) = false ∧ art4_110_opTijd k {} .verweer (Datum.nr ⟨2024, 6, 1⟩) = true ∧
    art4_110_opTijd {} { dood := d, uitersteWil := d, vernietigingsgrond := d } (.vordering { partijen := true }) (Datum.nr ⟨2021, 1, 2⟩) = false := by decide +kernel

/-- **Hoorde noch de dochter noch haar vader ooit van het testament, dan kan zij het nog altijd vernietigen**; wist haar vader ervan, dan loopt haar tijd af zonder dat zij iets weet. -/
theorem art4_110_onwetend : let d := some (Datum.nr ⟨2020, 1, 1⟩); let niets : Testamentkennis := { dood := none, uitersteWil := none, vernietigingsgrond := none }
    art4_110_opTijd niets niets (.vordering { partijen := true }) (Datum.nr ⟨2030, 1, 1⟩) = true ∧ art4_110_opTijd niets { dood := d, uitersteWil := d, vernietigingsgrond := d } (.vordering { partijen := true }) (Datum.nr ⟨2030, 1, 1⟩) = false := by decide +kernel

/-! ## Herroepen (art. 4:111, 4:112 en 4:114) -/

/-- In welke vorm iemand een beschikking wil herroepen. -/
@[artikel "4:111"]
inductive Herroepingsvorm where
  | uitersteWil (akte : Wilsakte) (samenMetAnder : Bool := false)
  /-- Bij een noodtestament of een onderhandse wil in nood. -/
  | noodtestament (t : Noodtestament) (binnenZesMaanden : Bool)
  | onderhandsInNood (o : OnderhandsInNood) (binnenZesMaanden : Bool)
  | codicil (c : Codicil)
  deriving DecidableEq, Repr

/-- Art. 4:111: hoe de herroeping ervoor staat. Er geldt dezelfde vorm als voor het maken. Een codicil kan dus alleen herroepen wat ook in een codicil gemaakt had kunnen worden. -/
@[artikel "4:111"]
def Herroepingsvorm.geldigheid (v : Herroepingsvorm) (beschikking : Codicilinhoud) : Geldigheid := match v with
  | .uitersteWil a s => a.geldigheid s
  | .noodtestament t b => t.geldigheid b
  | .onderhandsInNood o b => o.geldigheid b
  | .codicil c => c.geldigheid beschikking

/-- **"Hierbij herroep ik mijn testament" op een briefje werkt niet voor een erfstelling, wel voor de ring uit een eerder codicil.** Op een afgesneden eiland kan zo'n gedateerd briefje wel het hele testament herroepen. -/
theorem art4_111_briefje (b : Bool) : (Herroepingsvorm.codicil {}).geldigheid .anders = .nietig ∧ (Herroepingsvorm.codicil {}).geldigheid .klerenOfSieraden = .geldig ∧
    (Herroepingsvorm.uitersteWil (.notarieel true true true)).geldigheid .anders = .geldig ∧ (Herroepingsvorm.uitersteWil .thuisbewaard).geldigheid .anders = .nietig ∧
    (Herroepingsvorm.onderhandsInNood { gedagtekend := true } b).geldigheid .anders = .geldig := by cases b <;> decide

/-- Wat een latere uiterste wil met een eerdere beschikking doet (art. 4:112). -/
@[artikel "4:112"]
structure LatereWil where
  herroeptUitdrukkelijk : Bool := false
  /-- Voor welk deel van de waarde de eerdere beschikking door de latere onuitvoerbaar is geworden of vervangen is. -/
  onuitvoerbaarOfVervangen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:112: voor welke waarde de eerdere beschikking nog geldt: zij vervalt maar "voor zover". -/
@[artikel "4:112"]
def LatereWil.eerdereBlijft (l : LatereWil) (waarde : Nat) : Nat := if l.herroeptUitdrukkelijk then 0 else waarde - l.onuitvoerbaarOfVervangen

/-- **Een nieuw testament wist het oude niet vanzelf**: wat er naast kan bestaan, blijft gelden. Krijgt een nicht later zes van de twaalf borden die eerst allemaal voor een neef waren, dan houdt hij er zes. -/
theorem art4_112_naastElkaar (w : Nat) : ({} : LatereWil).eerdereBlijft w = w ∧ ({ onuitvoerbaarOfVervangen := 6 } : LatereWil).eerdereBlijft 12 = 6 ∧ ({ herroeptUitdrukkelijk := true } : LatereWil).eerdereBlijft w = 0 := ⟨rfl, rfl, rfl⟩

/-- Art. 4:114: is een beschikking herroepen doordat het stuk is vernietigd? Alleen bij een onderhands stuk dat niet in bewaring is gegeven en toch geldig is: een codicil, of een briefje in nood (art. 4:105). `doorErflater`: `none` als niets is bewezen; dan wordt vermoed dat hij het zelf deed. -/
@[artikel "4:114"]
def art4_114_herroepen (onderhandsNietInBewaring stukVernietigd : Bool) (doorErflater : Option Bool) : Bool := onderhandsNietInBewaring && stukVernietigd && doorErflater.getD true

/-- **Wie beweert dat een ander het codicil verscheurde, moet dat bewijzen**; lukt dat, dan geldt het nog, en is de dader onwaardig (art. 4:3). Verbrandt een testament bij de notaris, dan is het daarmee niet herroepen. -/
theorem art4_114_verscheurd (d : Option Bool) : art4_114_herroepen true true none = true ∧ art4_114_herroepen true true (some false) = false ∧ art4_3_onwaardig [(.knoeienMetUitersteWil, false)] = true ∧ art4_114_herroepen false true d = false := ⟨rfl, rfl, by decide, rfl⟩

/-- Wie precies zes maanden na het einde van de nood sterft, heeft nog een goed noodtestament. -/
theorem art4_107_laatsteDag : art4_107_vernietigbaar (some (Datum.nr ⟨2026, 1, 1⟩)) [] (Datum.nr ⟨2026, 7, 1⟩) = false := by decide +kernel

/-- **Elk van deze drie gebreken is op zichzelf genoeg voor nietigheid**: geen handtekening van de erflater, geen handtekening van de ambtenaar, of een onbevoegde. -/
theorem art4_109_elkGebrek (t : Noodtestament) (b : Bool) (h : t.akte.erflater.voldoet = false ∨ t.akte.ambtenaarTekende = false ∨ t.akte.situatie.bevoegd t.akte.ambtenaar = false) : t.geldigheid b = .nietig := by
  rcases h with h | h | h <;> simp [Noodtestament.geldigheid, h]

/-- **Mist een notariële wil één van beide handtekeningen, dan is hij nietig**; een ander vormgebrek maakt hem alleen vernietigbaar. -/
theorem art4_109_handtekening (b v : Bool) : (Wilsakte.notarieel false b v).geldigheid false = .nietig ∧ (Wilsakte.notarieel b false v).geldigheid false = .nietig ∧ (Wilsakte.notarieel true true false).geldigheid false = .vernietigbaar := by
  cases b <;> cases v <;> decide

end Wetgeving.BurgerlijkWetboek
