import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Mentorschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Behandeling

/-!
# Burgerlijk Wetboek Boek 7: informatie, toestemming en vertegenwoordiging van de patiënt (art. 7:448–7:451, 7:465 en 7:466)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

`Patient.nakomenJegens` zegt jegens wie de hulpverlener zijn plichten nakomt, `Patient.toestemmingVan` wie toestemming moet geven, en
`Toestemmingsvraag.magUitvoeren` of een verrichting mag.

**Lezingen.**
1. *Wie "niet in staat kan worden geacht tot een redelijke waardering van zijn belangen ter zake"* is een oordeel per kwestie en dus invoer (`kanWaarderen`).
2. *De partner wil niet (7:465 lid 3).* Dan komt de familie aan de beurt, net als wanneer er geen partner is. Andere lezing: alleen als een partner "ontbreekt".
3. *Naaste familie (7:465 lid 3).* De wet geeft geen volgorde tussen ouder, kind, broer, zus, grootouder en kleinkind. Wie van hen optreedt, is invoer.
4. *Curator en mentor (7:465 lid 2).* Zijn er allebei, dan gaat de curator voor. De tekst zegt daar niets over.
5. *Vertegenwoordiger tegen goede zorg (7:465 lid 4).* Is nakoming jegens hem niet verenigbaar met de zorg van een goed hulpverlener, dan is zijn toestemming niet nodig en houdt zijn weigering
   niets tegen. Of de verrichting zelf bij goede zorg hoort, volgt uit 7:453. De toestemming van de ouders die 7:450 lid 2 naast die van het kind vraagt, valt hier niet onder.
6. *Veronderstelde toestemming (7:466 lid 2).* Een geweigerde toestemming kan niet worden verondersteld te zijn gegeven.
7. *Spoed (7:466 lid 1).* Dit gaat alleen over toestemming van een vertegenwoordiger in plaats van de patiënt, dus ook bij bewusteloosheid. Wie zelf kan beslissen, moet ook bij spoed toestemmen.
   Is er geen vertegenwoordiger te vinden, dan mag een ingrijpende verrichting alleen bij spoed, en een andere op grond van veronderstelde toestemming (lid 2). Is de toestemming al geweigerd, dan ontbrak de tijd niet.
8. *Wilsonbekwaam kind van twaalf tot zestien.* De ouders beslissen dan in plaats van het kind (7:465 lid 2), dus ook in plaats van zijn eigen toestemming. De uitzondering van 7:450 lid 2 ("kan evenwel zonder de toestemming van
   de ouders") neemt alleen de toestemming weg die náást die van het kind nodig is. Andere lezing: zij geldt voor elk kind van twaalf tot zestien.
9. *Schriftelijke weigering vooraf (7:450 lid 3).* Zij gaat voor op toestemming van een vertegenwoordiger en op spoed, tenzij de hulpverlener gegronde redenen heeft om af te wijken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Informeren en overleggen (art. 7:448 en 7:449) -/

/-- Art. 7:448 lid 1 en 3: wat de hulpverlener bij het informeren en overleggen doet. -/
@[artikel "7:448" 1, artikel "7:448" 3]
structure Behandeloverleg where
  /-- "op duidelijke wijze" -/
  duidelijk : Bool := true
  /-- Passend bij het bevattingsvermogen van de patiënt. Dat geldt ook voor een kind onder de twaalf. -/
  passendBijBegrip : Bool := true
  tijdig : Bool := true
  /-- Overlegd over het voorgenomen onderzoek en de voorgestelde behandeling. -/
  overVoorstel : Bool := true
  /-- Overlegd over de ontwikkelingen in het onderzoek, de behandeling en de gezondheidstoestand. -/
  overOntwikkelingen : Bool := true
  /-- Lid 3: de hulpverlener stelt zich op de hoogte van de situatie en behoeften van de patiënt. -/
  behoeftenNagegaan : Bool := true
  /-- Lid 3: hij nodigt de patiënt uit om vragen te stellen. -/
  vragenUitgenodigd : Bool := true
  /-- Lid 3: de patiënt vroeg om schriftelijke of elektronische informatie. -/
  opSchriftGevraagd : Bool := false
  opSchriftGegeven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:448 lid 1 en 3: is goed overlegd? -/
@[artikel "7:448" 1, artikel "7:448" 3]
def Behandeloverleg.voldoet (o : Behandeloverleg) : Bool :=
  o.duidelijk && o.passendBijBegrip && o.tijdig && o.overVoorstel && o.overOntwikkelingen && o.behoeftenNagegaan && o.vragenUitgenodigd &&
    (!o.opSchriftGevraagd || o.opSchriftGegeven)

/-- **Elke stap van het overleg is nodig, en informatie op papier alleen als de patiënt erom vraagt.** -/
theorem art7_448_lid1_lid3 : ({} : Behandeloverleg).voldoet = true ∧ ({ opSchriftGevraagd := true } : Behandeloverleg).voldoet = false ∧
    ({ opSchriftGevraagd := true, opSchriftGegeven := true } : Behandeloverleg).voldoet = true ∧
    (∀ o ∈ [({ duidelijk := false } : Behandeloverleg), { passendBijBegrip := false }, { tijdig := false }, { overVoorstel := false }, { overOntwikkelingen := false },
      { behoeftenNagegaan := false }, { vragenUitgenodigd := false }], o.voldoet = false) := by decide

/-- Waarover de patiënt wordt ingelicht (art. 7:448 lid 2 onder a tot en met e). -/
@[artikel "7:448" 2]
inductive Inlichtingsonderwerp where
  /-- a: de aard en het doel van het onderzoek, de behandeling of de verrichtingen. -/
  | aardEnDoel
  /-- b: gevolgen en risico's, ook van niet behandelen. -/
  | gevolgenEnRisicos
  /-- c: andere mogelijke methoden, ook van andere hulpverleners. -/
  | andereMethoden
  /-- d: de staat van en de vooruitzichten voor de gezondheid. -/
  | staatEnVooruitzichten
  /-- e: wanneer het kan en hoe lang het duurt. -/
  | termijnEnDuur
  deriving DecidableEq, Repr

/-- Eén inlichting en de vraag of de patiënt haar krijgt. -/
@[artikel "7:448" 2, artikel "7:448" 4, artikel "7:449"]
structure Inlichting where
  /-- Lid 2: de patiënt dient dit redelijkerwijs te weten. -/
  redelijkerwijsNodig : Bool := true
  /-- Lid 4: op dit moment zou het verstrekken "kennelijk ernstig nadeel voor de patiënt" opleveren. -/
  kennelijkErnstigNadeel : Bool := false
  /-- Lid 4, laatste zin: daarover is eerst een andere hulpverlener geraadpleegd. -/
  collegaGeraadpleegd : Bool := false
  /-- Art. 7:449: de patiënt heeft te kennen gegeven geen inlichtingen te willen. -/
  wilNietWeten : Bool := false
  /-- Art. 7:449: het belang bij niet weten weegt niet op tegen het nadeel voor hemzelf of anderen. -/
  nadeelWeegtZwaarder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:448 lid 4: mag de hulpverlener de inlichting nu achterhouden? Zodra het nadeel niet meer te duchten is, mag dat niet meer en krijgt de patiënt haar alsnog. -/
@[artikel "7:448" 4]
def Inlichting.magOnthouden (i : Inlichting) : Bool := i.kennelijkErnstigNadeel && i.collegaGeraadpleegd

/-- Art. 7:449: blijft de inlichting achterwege omdat de patiënt haar niet wil? -/
@[artikel "7:449"]
def Inlichting.nietGewenst (i : Inlichting) : Bool := i.wilNietWeten && !i.nadeelWeegtZwaarder

/-- Art. 7:448 lid 2 en 4 en 7:449 samen: moet de hulpverlener deze inlichting nu aan de patiënt geven? -/
@[artikel "7:448" 2, artikel "7:448" 4, artikel "7:449"]
def Inlichting.moetGeven (i : Inlichting) : Bool := i.redelijkerwijsNodig && !i.magOnthouden && !i.nietGewenst

/-- Art. 7:448 lid 4, tweede zin: moet een achtergehouden inlichting aan een ander dan de patiënt worden gegeven? Als het belang van de patiënt dat vereist. -/
@[artikel "7:448" 4]
def Inlichting.aanAnder (i : Inlichting) (belangPatientVereist : Bool) : Bool := i.magOnthouden && belangPatientVereist

/-- **Een arts mag slecht nieuws niet op eigen houtje achterhouden: eerst overlegt hij met een collega.** Is het gevaar voorbij, dan moet hij het alsnog vertellen. Wie niets wil weten, hoort niets, tenzij dat hemzelf
of anderen te veel schaadt. -/
theorem art7_448_449_moetGeven :
    ({} : Inlichting).moetGeven = true ∧ ({ redelijkerwijsNodig := false } : Inlichting).moetGeven = false ∧
    ({ kennelijkErnstigNadeel := true } : Inlichting).moetGeven = true ∧ ({ kennelijkErnstigNadeel := true, collegaGeraadpleegd := true } : Inlichting).moetGeven = false ∧
    ({ collegaGeraadpleegd := true } : Inlichting).moetGeven = true ∧ ({ wilNietWeten := true } : Inlichting).moetGeven = false ∧
    ({ wilNietWeten := true, nadeelWeegtZwaarder := true } : Inlichting).moetGeven = true ∧
    ({ kennelijkErnstigNadeel := true, collegaGeraadpleegd := true } : Inlichting).aanAnder true = true ∧
    ({ kennelijkErnstigNadeel := true, collegaGeraadpleegd := true } : Inlichting).aanAnder false = false ∧ ({ kennelijkErnstigNadeel := true } : Inlichting).aanAnder true = false := by decide

/-- Art. 7:448 lid 2: is de patiënt ingelicht over alles wat hij moet horen? `over`: de feiten per onderwerp; `gegeven`: waarover hij is ingelicht. -/
@[artikel "7:448" 2]
def art7_448_lid2_ingelicht (over : Inlichtingsonderwerp → Inlichting) (gegeven : List Inlichtingsonderwerp) : Bool :=
  [Inlichtingsonderwerp.aardEnDoel, .gevolgenEnRisicos, .andereMethoden, .staatEnVooruitzichten, .termijnEnDuur].all fun o => !(over o).moetGeven || gegeven.contains o

/-- **Alle vijf de onderwerpen tellen: wie de alternatieven of de wachttijd verzwijgt, heeft niet genoeg verteld.** Wat de patiënt niet hoeft te weten, hoeft er niet bij. -/
theorem art7_448_lid2_vijf :
    let alles : List Inlichtingsonderwerp := [.aardEnDoel, .gevolgenEnRisicos, .andereMethoden, .staatEnVooruitzichten, .termijnEnDuur]
    art7_448_lid2_ingelicht (fun _ => {}) alles = true ∧ (∀ o ∈ alles, art7_448_lid2_ingelicht (fun _ => {}) (alles.filter (· != o)) = false) ∧
    art7_448_lid2_ingelicht (fun o => { redelijkerwijsNodig := o != .andereMethoden }) (alles.filter (· != .andereMethoden)) = true := by decide

/-! ## Jegens wie de hulpverlener nakomt (art. 7:465) -/

/-- Naaste familie van art. 7:465 lid 3. -/
@[artikel "7:465" 3]
inductive NaasteFamilie where
  | ouder | kind | broerOfZus | grootouder | kleinkind
  deriving DecidableEq, Repr

/-- Wie voor de patiënt optreedt. -/
@[artikel "7:465" 1, artikel "7:465" 2, artikel "7:465" 3]
inductive Zorgvertegenwoordiger where
  /-- "de ouders die het gezag over de patiënt uitoefenen dan wel … zijn voogd" -/
  | gezag
  | curator
  | mentor
  /-- Door de patiënt schriftelijk gemachtigd. -/
  | gemachtigde
  /-- "de echtgenoot, de geregistreerde partner of andere levensgezel" -/
  | partner
  | familie (wie : NaasteFamilie)
  deriving DecidableEq, Repr

/-- De patiënt op een dag. -/
@[artikel "7:450", artikel "7:465"]
structure Patient where
  geboren : Datum
  /-- Art. 1:253ha: door de rechter meerderjarig verklaard. -/
  meerderjarigVerklaard : Bool := false
  /-- In staat tot een redelijke waardering van zijn belangen ter zake (lezing 1). -/
  kanWaarderen : Bool := true
  curatelen : List Curatele := []
  /-- Er is een mentorschap ten behoeve van hem ingesteld. -/
  mentorschap : Bool := false
  /-- Lid 3: er is iemand schriftelijk gemachtigd, en hij treedt op. -/
  gemachtigdeTreedtOp : Bool := false
  /-- Lid 3: er is een echtgenoot, partner of levensgezel, en die wenst het. -/
  partnerWil : Bool := false
  /-- Lid 3: het familielid dat het wenst te doen. -/
  familieWil : Option NaasteFamilie := none
  deriving DecidableEq, Repr

/-- Art. 7:465 lid 3: de volgorde voor een meerderjarige zonder curator of mentor (lezing 2 en 3). -/
@[artikel "7:465" 3]
def Patient.volgordeLid3 (p : Patient) : Option Zorgvertegenwoordiger :=
  if p.gemachtigdeTreedtOp then some .gemachtigde else if p.partnerWil then some .partner else p.familieWil.map .familie

/-- Jegens wie de hulpverlener zijn plichten nakomt. -/
@[artikel "7:465"]
inductive Nakomingspartij where
  | patient
  | vertegenwoordiger (v : Zorgvertegenwoordiger)
  /-- De patiënt kan niet zelf beslissen en er is niemand van lid 3. -/
  | niemand
  deriving DecidableEq, Repr

/-- Art. 7:465 lid 1 tot en met 3: jegens wie de hulpverlener zijn plichten op dag `op` nakomt. Onder de twaalf altijd de ouders of voogd; vanaf twaalf alleen als de patiënt zijn belangen niet redelijk kan
waarderen, en dan bij een meerderjarige de curator, de mentor of de personen van lid 3. -/
@[artikel "7:465" 1, artikel "7:465" 2, artikel "7:465" 3]
def Patient.nakomenJegens (p : Patient) (op : Datum) : Nakomingspartij :=
  if !p.geboren.leeftijdBereikt op 12 then .vertegenwoordiger .gezag
  else if p.kanWaarderen then .patient
  else if art1_233_minderjarig p.geboren op p.meerderjarigVerklaard then .vertegenwoordiger .gezag
  else if staatOnderCuratele p.curatelen op.nr then .vertegenwoordiger .curator
  else if p.mentorschap then .vertegenwoordiger .mentor
  else match p.volgordeLid3 with
    | some v => .vertegenwoordiger v
    | none => .niemand

/-- Is de toestemming van deze persoon nodig (art. 7:450 en 7:465)? Van wie in plaats van de patiënt optreedt, en van de ouders of voogd naast een kind van twaalf tot zestien. -/
@[artikel "7:450" 2, artikel "7:465"]
def Patient.toestemmingNodigVan (p : Patient) (op : Datum) (v : Zorgvertegenwoordiger) : Bool :=
  match p.nakomenJegens op with
  | .vertegenwoordiger w => v == w
  | .patient => v == .gezag && art1_233_minderjarig p.geboren op p.meerderjarigVerklaard && !p.geboren.leeftijdBereikt op 16
  | .niemand => false

/-- Art. 7:465 lid 4: jegens wie de hulpverlener nakomt als hij de zorg van een goed hulpverlener meeweegt. Is nakoming jegens de vertegenwoordiger daarmee niet verenigbaar, dan jegens niemand. -/
@[artikel "7:465" 4]
def Patient.nakomenMetGoedeZorg (p : Patient) (op : Datum) (onverenigbaar : Bool) : Nakomingspartij :=
  match p.nakomenJegens op with
  | .vertegenwoordiger v => if onverenigbaar then .niemand else .vertegenwoordiger v
  | n => n

/-- Art. 7:448 lid 1: wie de hulpverlener inlicht: wie van art. 7:465 volgt, en een kind onder de twaalf zelf ook, op een manier die bij zijn bevattingsvermogen past (tweede zin). -/
@[artikel "7:448" 1, artikel "7:465" 1]
def Patient.inlichten (p : Patient) (op : Datum) (ouderOnverenigbaar : Bool := false) : List Nakomingspartij :=
  (if p.geboren.leeftijdBereikt op 12 then [] else [.patient]) ++ [p.nakomenMetGoedeZorg op ouderOnverenigbaar]

/-- **Een kind van acht krijgt zelf uitleg, naast zijn ouders.** Werkt een vertegenwoordiger goede zorg tegen, dan hoeft de arts niet met hem verder; de patiënt zelf houdt zijn rechten altijd. -/
theorem art7_448_lid1_kind (b : Bool) : let kind : Patient := { geboren := ⟨2018, 1, 1⟩ }
    kind.inlichten ⟨2026, 12, 31⟩ true = [.patient, .niemand] ∧ kind.inlichten ⟨2026, 12, 31⟩ = [.patient, .vertegenwoordiger .gezag] ∧ kind.inlichten ⟨2030, 1, 1⟩ = [.patient] ∧
    kind.nakomenMetGoedeZorg ⟨2026, 12, 31⟩ true = .niemand ∧ kind.nakomenMetGoedeZorg ⟨2026, 12, 31⟩ false = .vertegenwoordiger .gezag ∧
    kind.nakomenMetGoedeZorg ⟨2030, 1, 1⟩ b = .patient := by cases b <;> decide

/-- **Tot twaalf jaar beslissen de ouders, daarna de patiënt als hij dat kan.** Kan hij het niet, dan de ouders zolang hij minderjarig is, en daarna in deze volgorde: curator, mentor, gemachtigde, partner en
familie. Een volwassene onder curatele die zijn belangen wel kan waarderen, beslist zelf. -/
theorem art7_465_volgorde :
    let op : Datum := ⟨2026, 12, 31⟩
    let kind : Patient := { geboren := ⟨2015, 1, 1⟩ }
    let volwassen : Patient := { geboren := ⟨1950, 1, 1⟩, kanWaarderen := false }
    let c : Curatele := { uitgesproken := Datum.nr ⟨2020, 1, 1⟩ }
    kind.nakomenJegens op = .vertegenwoordiger .gezag ∧ kind.nakomenJegens ⟨2027, 1, 1⟩ = .patient ∧
    ({ kind with kanWaarderen := false } : Patient).nakomenJegens ⟨2032, 12, 31⟩ = .vertegenwoordiger .gezag ∧
    ({ kind with kanWaarderen := false } : Patient).nakomenJegens ⟨2033, 1, 1⟩ = .niemand ∧
    ({ volwassen with kanWaarderen := true, curatelen := [c], mentorschap := true } : Patient).nakomenJegens op = .patient ∧
    ({ volwassen with curatelen := [c], gemachtigdeTreedtOp := true } : Patient).nakomenJegens op = .vertegenwoordiger .curator ∧
    ({ volwassen with curatelen := [c], mentorschap := true } : Patient).nakomenJegens op = .vertegenwoordiger .curator ∧
    ({ volwassen with mentorschap := true, gemachtigdeTreedtOp := true } : Patient).nakomenJegens op = .vertegenwoordiger .mentor ∧
    ({ volwassen with gemachtigdeTreedtOp := true, partnerWil := true, familieWil := some .kind } : Patient).nakomenJegens op = .vertegenwoordiger .gemachtigde ∧
    ({ volwassen with partnerWil := true, familieWil := some .kind } : Patient).nakomenJegens op = .vertegenwoordiger .partner ∧
    ({ volwassen with familieWil := some .kleinkind } : Patient).nakomenJegens op = .vertegenwoordiger (.familie .kleinkind) ∧ volwassen.nakomenJegens op = .niemand := by decide +kernel

/-- **Een mentor neemt een patiënt die zelf kan beslissen niets af.** Art. 1:453 lid 1 laat de betrokkene bevoegd als dat uit de wet volgt, en art. 7:465 lid 2 schakelt de mentor pas in als de patiënt
zijn belangen niet kan waarderen. -/
theorem art7_465_lid2_mentor (p : Patient) (op : Datum) (h12 : p.geboren.leeftijdBereikt op 12 = true) (hk : p.kanWaarderen = true) :
    p.nakomenJegens op = .patient ∧
    ({ over := .zorg, rechtshandeling := true, bevoegdDoorWet := p.nakomenJegens op == .patient } : Mentorhandeling).betrokkeneBevoegd = true := by
  have h : p.nakomenJegens op = .patient := by simp [Patient.nakomenJegens, h12, hk]
  exact ⟨h, by rw [h]; decide⟩

/-- Is dit een persoon "als bedoeld in de leden 2 of 3" (art. 7:465 lid 5 en 6)? Ook de ouders of voogd, maar alleen van een patiënt van twaalf of ouder. -/
@[artikel "7:465" 5, artikel "7:465" 6]
def Patient.persoonVanLid2Of3 (p : Patient) (op : Datum) : Bool :=
  p.geboren.leeftijdBereikt op 12 && match p.nakomenJegens op with
    | .vertegenwoordiger _ => true
    | _ => false

/-- Art. 7:465 lid 5: doet de vertegenwoordiger van lid 2 of 3 wat hij moet? Hij betracht de zorg van een goed vertegenwoordiger en betrekt de patiënt zoveel mogelijk. Voor de ouders van een kind onder de twaalf
stelt dit lid geen eis. -/
@[artikel "7:465" 5]
def Patient.vertegenwoordigerVoldoet (p : Patient) (op : Datum) (zorgGoedVertegenwoordiger patientBetrokken : Bool) : Bool :=
  !p.persoonVanLid2Of3 op || (zorgGoedVertegenwoordiger && patientBetrokken)

/-! ## Toestemming (art. 7:450, 7:465 en 7:466) -/

/-- Een weigering uit de tijd dat de patiënt nog zelf kon beslissen (art. 7:450 lid 3). -/
@[artikel "7:450" 3]
structure Voorafweigering where
  /-- "geuit in schriftelijke vorm" -/
  schriftelijk : Bool := true
  /-- "toen deze tot bedoelde redelijke waardering nog in staat was" -/
  toenInStaat : Bool := true
  /-- Zij gaat over deze verrichting. -/
  dezeVerrichting : Bool := true
  deriving DecidableEq, Repr

/-- Het antwoord van iemand wiens toestemming wordt gevraagd. -/
inductive Zorgantwoord where
  | gegeven
  | geweigerd
  /-- Er is nog niets gevraagd of geantwoord. -/
  | geen
  deriving DecidableEq, Repr

/-- Wat voor een verrichting is afgesproken, en onder welke omstandigheden. -/
@[artikel "7:450", artikel "7:465" 4, artikel "7:465" 6, artikel "7:466"]
structure Toestemmingsvraag where
  patient : Patient
  op : Datum
  /-- Een verrichting "van ingrijpende aard". -/
  ingrijpend : Bool := true
  antwoordPatient : Zorgantwoord := .geen
  /-- De antwoorden van de vertegenwoordiger; bij gezag van elke ouder met gezag, of van de voogd. -/
  antwoordVertegenwoordiger : List Zorgantwoord := []
  /-- De verrichting is "kennelijk nodig teneinde ernstig nadeel voor de patiënt te voorkomen". -/
  kennelijkNodig : Bool := false
  /-- Art. 7:466 lid 1: onverwijlde uitvoering is daarvoor nodig, zodat de tijd ontbreekt om toestemming te vragen. -/
  geenTijd : Bool := false
  /-- Art. 7:450 lid 2: ook na de weigering door de ouders of voogd blijft het kind de verrichting weloverwogen wensen. -/
  blijftWensen : Bool := false
  /-- Art. 7:450 lid 3: een eerdere weigering van de patiënt. -/
  weigeringVooraf : Option Voorafweigering := none
  /-- Art. 7:450 lid 3, laatste zin: de hulpverlener acht gegronde redenen aanwezig om daarvan af te wijken. -/
  gegrondeRedenen : Bool := false
  /-- Art. 7:465 lid 6: de patiënt verzet zich. -/
  patientVerzet : Bool := false
  /-- Art. 7:465 lid 4: nakoming jegens de vertegenwoordiger is niet verenigbaar met de zorg van een goed hulpverlener. -/
  onverenigbaarMetGoedeZorg : Bool := false
  deriving DecidableEq, Repr

/-- Wiens toestemming nodig is: `(van de patiënt zelf, van zijn vertegenwoordiger of de ouders)`. -/
@[artikel "7:450" 1, artikel "7:450" 2, artikel "7:465"]
def Patient.toestemmingVan (p : Patient) (op : Datum) : Bool × Bool :=
  match p.nakomenJegens op with
  | .patient => (true, art1_233_minderjarig p.geboren op p.meerderjarigVerklaard && !p.geboren.leeftijdBereikt op 16)
  | .vertegenwoordiger _ | .niemand => (false, true)

/-- **Onder de twaalf beslissen de ouders, van twaalf tot zestien kind en ouders samen, en vanaf zestien de patiënt alleen.** Kan een kind van veertien zijn belangen niet waarderen, dan beslissen de ouders alleen. -/
theorem art7_450_leeftijden :
    let p : Patient := { geboren := ⟨2010, 6, 15⟩ }
    p.toestemmingVan ⟨2022, 6, 14⟩ = (false, true) ∧ p.toestemmingVan ⟨2022, 6, 15⟩ = (true, true) ∧ p.toestemmingVan ⟨2026, 6, 14⟩ = (true, true) ∧
    p.toestemmingVan ⟨2026, 6, 15⟩ = (true, false) ∧ p.toestemmingVan ⟨2028, 6, 15⟩ = (true, false) ∧
    ({ p with kanWaarderen := false } : Patient).toestemmingVan ⟨2024, 6, 15⟩ = (false, true) := by decide

/-- Art. 7:466 lid 2: is de toestemming er? Bij een verrichting die niet ingrijpend is, mag zij worden verondersteld, maar niet na een weigering (lezing 6). -/
@[artikel "7:466" 2]
def Zorgantwoord.isEr (a : Zorgantwoord) (ingrijpend : Bool) : Bool := a == .gegeven || (a == .geen && !ingrijpend)

/-- Heeft de vertegenwoordiger, of hebben alle ouders met gezag, toegestemd? -/
@[artikel "7:450" 2, artikel "7:466" 2]
def Toestemmingsvraag.vertegenwoordigerStemtToe (t : Toestemmingsvraag) : Bool :=
  if t.antwoordVertegenwoordiger.isEmpty then Zorgantwoord.geen.isEr t.ingrijpend else t.antwoordVertegenwoordiger.all (·.isEr t.ingrijpend)

/-- Art. 7:450 lid 3: moet een schriftelijke weigering van vroeger worden opgevolgd? Alleen bij een patiënt van zestien of ouder die zijn belangen nu niet redelijk kan waarderen. -/
@[artikel "7:450" 3]
def Toestemmingsvraag.weigeringVoorafGeldt (t : Toestemmingsvraag) : Bool :=
  t.patient.geboren.leeftijdBereikt t.op 16 && !t.patient.kanWaarderen && (t.weigeringVooraf.any fun w => w.schriftelijk && w.toenInStaat && w.dezeVerrichting) && !t.gegrondeRedenen

/-- Art. 7:466 lid 1: kan het zonder toestemming van de vertegenwoordiger omdat er geen tijd is? Alleen als uitsluitend zijn toestemming nodig is, en niet als zij al is geweigerd (lezing 7). -/
@[artikel "7:466" 1]
def Toestemmingsvraag.spoed (t : Toestemmingsvraag) : Bool := !(t.patient.toestemmingVan t.op).1 && t.kennelijkNodig && t.geenTijd && !t.antwoordVertegenwoordiger.contains .geweigerd

/-- Art. 7:450 lid 2, tweede zin: kan het bij een kind van twaalf tot zestien zonder de ouders of voogd? -/
@[artikel "7:450" 2]
def Toestemmingsvraag.zonderOuders (t : Toestemmingsvraag) : Bool :=
  t.kennelijkNodig || (t.antwoordVertegenwoordiger.contains .geweigerd && t.blijftWensen)

/-- Art. 7:450, 7:465 lid 4 en 6 en 7:466 samen: mag de verrichting worden uitgevoerd, wat de toestemming betreft? -/
@[artikel "7:450" 1, artikel "7:450" 2, artikel "7:450" 3, artikel "7:465" 4, artikel "7:465" 6, artikel "7:466" 1, artikel "7:466" 2]
def Toestemmingsvraag.magUitvoeren (t : Toestemmingsvraag) : Bool :=
  match t.patient.toestemmingVan t.op with
  | (true, ouders) => t.antwoordPatient.isEr t.ingrijpend && (!ouders || t.vertegenwoordigerStemtToe || t.zonderOuders)
  | (false, _) =>
    !t.weigeringVoorafGeldt && !(t.patient.persoonVanLid2Of3 t.op && t.ingrijpend && t.patientVerzet && !t.kennelijkNodig) &&
      (t.spoed || (match t.patient.nakomenJegens t.op with
        | .vertegenwoordiger _ => t.vertegenwoordigerStemtToe || t.onverenigbaarMetGoedeZorg
        | _ => Zorgantwoord.geen.isEr t.ingrijpend))

/-- Een operatie bij een kind van dertien. -/
def operatieKind : Toestemmingsvraag := { patient := { geboren := ⟨2013, 1, 1⟩ }, op := ⟨2026, 12, 31⟩ }

/-- Een operatie bij een volwassene die niet zelf kan beslissen en van wie de partner optreedt. -/
def operatieDement : Toestemmingsvraag := { patient := { geboren := ⟨1945, 1, 1⟩, kanWaarderen := false, partnerWil := true }, op := ⟨2026, 12, 31⟩ }

/-- **Zonder toestemming van de patiënt gebeurt er niets, ook niet als het zijn leven redt.** Bij een kleine verrichting mag zijn toestemming worden aangenomen, maar niet als hij nee zegt. -/
theorem art7_450_lid1_eigenBeslissing (p : Patient) (op : Datum) (h : p.nakomenJegens op = .patient) (l : List Zorgantwoord) (b s : Bool) :
    ({ patient := p, op := op, antwoordPatient := .geweigerd, antwoordVertegenwoordiger := l, kennelijkNodig := b, geenTijd := b, ingrijpend := s } : Toestemmingsvraag).magUitvoeren = false ∧
    ({ patient := p, op := op, antwoordVertegenwoordiger := l, kennelijkNodig := b, geenTijd := b } : Toestemmingsvraag).magUitvoeren = false := by
  constructor <;> simp [Toestemmingsvraag.magUitvoeren, Patient.toestemmingVan, h, Zorgantwoord.isEr]

/-- **Bij een kind van dertien moeten het kind en beide ouders met gezag ja zeggen.** Weigert een ouder, dan mag het toch als het kind het weloverwogen blijft willen of als het nodig is om ernstig nadeel te voorkomen. Vóór
een weigering helpt de wens van het kind niet, en zonder ja van het kind mag het nooit. -/
theorem art7_450_lid2_kind :
    ({ operatieKind with antwoordPatient := .gegeven, antwoordVertegenwoordiger := [.gegeven, .gegeven] } : Toestemmingsvraag).magUitvoeren = true ∧
    ({ operatieKind with antwoordPatient := .gegeven, antwoordVertegenwoordiger := [.gegeven, .geweigerd] } : Toestemmingsvraag).magUitvoeren = false ∧
    ({ operatieKind with antwoordPatient := .gegeven, antwoordVertegenwoordiger := [.gegeven, .geen] } : Toestemmingsvraag).magUitvoeren = false ∧
    ({ operatieKind with antwoordPatient := .gegeven, antwoordVertegenwoordiger := [.gegeven, .geweigerd], blijftWensen := true } : Toestemmingsvraag).magUitvoeren = true ∧
    ({ operatieKind with antwoordPatient := .gegeven, blijftWensen := true } : Toestemmingsvraag).magUitvoeren = false ∧
    ({ operatieKind with antwoordPatient := .gegeven, kennelijkNodig := true } : Toestemmingsvraag).magUitvoeren = true ∧
    ({ operatieKind with antwoordVertegenwoordiger := [.gegeven], kennelijkNodig := true, geenTijd := true } : Toestemmingsvraag).magUitvoeren = false ∧
    ({ operatieKind with ingrijpend := false } : Toestemmingsvraag).magUitvoeren = true ∧
    ({ operatieKind with ingrijpend := false, antwoordVertegenwoordiger := [.geweigerd] } : Toestemmingsvraag).magUitvoeren = false := by decide

/-- **Een schriftelijke weigering van vroeger gaat voor op het ja van de partner en op spoed.** De arts kan er alleen met gegronde redenen van afwijken. Zij telt niet als zij mondeling was, als de patiënt toen al niet meer kon beslissen, als hij nu
zelf kan beslissen of als hij nog geen zestien is. -/
theorem art7_450_lid3_weigeringVooraf :
    let ja := { operatieDement with antwoordVertegenwoordiger := [.gegeven] }
    ja.magUitvoeren = true ∧ { ja with weigeringVooraf := some {} }.magUitvoeren = false ∧ { ja with weigeringVooraf := some {}, kennelijkNodig := true, geenTijd := true }.magUitvoeren = false ∧
    { ja with weigeringVooraf := some {}, gegrondeRedenen := true }.magUitvoeren = true ∧ { ja with weigeringVooraf := some { schriftelijk := false } }.magUitvoeren = true ∧
    { ja with weigeringVooraf := some { toenInStaat := false } }.magUitvoeren = true ∧ { ja with weigeringVooraf := some { dezeVerrichting := false } }.magUitvoeren = true ∧
    { ja with weigeringVooraf := some {}, patient := { ja.patient with kanWaarderen := true }, antwoordPatient := .gegeven }.magUitvoeren = true ∧
    { ja with weigeringVooraf := some {}, patient := { geboren := ⟨2011, 1, 1⟩, kanWaarderen := false } }.magUitvoeren = true ∧
    { ja with weigeringVooraf := some {}, patient := { geboren := ⟨2010, 12, 31⟩, kanWaarderen := false } }.magUitvoeren = false := by decide +kernel

/-- **Verzet de patiënt zich tegen een ingrijpende verrichting, dan is het ja van zijn vertegenwoordiger niet genoeg.** Het mag dan alleen om ernstig nadeel te voorkomen. Voor een kind onder de twaalf geldt dat niet. -/
theorem art7_465_lid6_verzet :
    let ja := { operatieDement with antwoordVertegenwoordiger := [.gegeven], patientVerzet := true }
    ja.magUitvoeren = false ∧ { ja with kennelijkNodig := true }.magUitvoeren = true ∧ { ja with ingrijpend := false }.magUitvoeren = true ∧
    { ja with patient := { geboren := ⟨2020, 1, 1⟩ } }.magUitvoeren = true ∧ { ja with patient := { geboren := ⟨2012, 1, 1⟩, kanWaarderen := false } }.magUitvoeren = false := by decide +kernel

/-- **De toestemming van een mentor is alleen nodig als de patiënt zelf niet kan beslissen** (art. 1:453 lid 1 en 2 met 7:450 lid 1 en 7:465 lid 2). Kan de patiënt het wel, dan is alleen zijn eigen toestemming nodig en maakt de wet hem bevoegd. Volgens art. 1:453 lid 2, zoals het hier is gelezen, kan de mentor hem ook dan vertegenwoordigen;
pas art. 7:465 lid 2 zet hem voor de behandeling buiten spel. -/
theorem art7_450_naastMentor (k : Bool) : let p : Patient := { geboren := ⟨1950, 1, 1⟩, kanWaarderen := k, mentorschap := true }; let op : Datum := ⟨2026, 12, 31⟩
    let h : Mentorhandeling := { over := .zorg, rechtshandeling := true, bevoegdDoorWet := (p.toestemmingVan op).1 }
    p.toestemmingVan op = (k, !k) ∧ h.betrokkeneBevoegd = k ∧ p.toestemmingNodigVan op .mentor = !k ∧ h.mentorBevoegd = true := by cases k <;> decide +kernel

/-- **Verzet tegen een ingreep telt in Boek 1 en Boek 7 even zwaar**: zegt de mentor ja voor een patiënt die zelf niet kan beslissen, dan mag de behandeling volgens art. 7:465 lid 6 precies als art. 1:453 lid 5 haar laat doorgaan, dus bij verzet tegen iets ingrijpends alleen als zij kennelijk nodig is om ernstig nadeel te voorkomen. -/
theorem art7_465_lid6_alsMentorschap (ingrijpend verzet nodig rechtshandeling : Bool) :
    ({ patient := { geboren := ⟨1950, 1, 1⟩, kanWaarderen := false, mentorschap := true }, op := ⟨2026, 12, 31⟩, antwoordVertegenwoordiger := [.gegeven], ingrijpend, patientVerzet := verzet, kennelijkNodig := nodig } : Toestemmingsvraag).magUitvoeren =
      ({ over := .zorg, rechtshandeling } : Mentorhandeling).magDoorgaan ingrijpend verzet nodig := by
  cases ingrijpend <;> cases verzet <;> cases nodig <;> cases rechtshandeling <;> decide +kernel

/-- **Is er geen tijd om de partner te bereiken, dan mag de arts ernstig nadeel voorkomen.** Is er wel tijd, dan is zijn ja nodig, tenzij goede zorg zich daartegen verzet. Is er niemand, dan mag een ingreep alleen bij spoed en bloeddruk meten ook zonder, tenzij de patiënt dat eerder schriftelijk weigerde. -/
theorem art7_466_spoed :
    operatieDement.magUitvoeren = false ∧ { operatieDement with kennelijkNodig := true, geenTijd := true }.magUitvoeren = true ∧
    { operatieDement with kennelijkNodig := true }.magUitvoeren = false ∧ { operatieDement with geenTijd := true }.magUitvoeren = false ∧
    { operatieDement with ingrijpend := false }.magUitvoeren = true ∧ { operatieDement with antwoordVertegenwoordiger := [.geweigerd] }.magUitvoeren = false ∧
    { operatieDement with antwoordVertegenwoordiger := [.geweigerd], onverenigbaarMetGoedeZorg := true }.magUitvoeren = true ∧
    { operatieDement with patient := { operatieDement.patient with partnerWil := false } }.magUitvoeren = false ∧
    { operatieDement with patient := { operatieDement.patient with partnerWil := false }, kennelijkNodig := true, geenTijd := true }.magUitvoeren = true ∧
    { operatieDement with patient := { operatieDement.patient with partnerWil := false }, ingrijpend := false }.magUitvoeren = true ∧
    { operatieDement with antwoordVertegenwoordiger := [.geweigerd], kennelijkNodig := true, geenTijd := true }.magUitvoeren = false ∧
    { operatieDement with patient := { geboren := ⟨2012, 1, 1⟩, kanWaarderen := false }, kennelijkNodig := true }.magUitvoeren = false := by decide +kernel

/-- **Een partner of ouder die voor een patiënt van twaalf of ouder beslist, moet dat goed doen en hem erbij betrekken.** Op zijn twaalfde verjaardag begint dat; wie zelf beslist, heeft geen vertegenwoordiger. -/
theorem art7_465_lid5_goed :
    operatieDement.patient.vertegenwoordigerVoldoet ⟨2026, 12, 31⟩ true true = true ∧ operatieDement.patient.vertegenwoordigerVoldoet ⟨2026, 12, 31⟩ true false = false ∧
    operatieDement.patient.vertegenwoordigerVoldoet ⟨2026, 12, 31⟩ false true = false ∧
    ({ geboren := ⟨2012, 1, 1⟩, kanWaarderen := false } : Patient).vertegenwoordigerVoldoet ⟨2026, 12, 31⟩ false true = false ∧
    ({ geboren := ⟨2020, 1, 1⟩ } : Patient).vertegenwoordigerVoldoet ⟨2026, 12, 31⟩ false false = true ∧
    ({ geboren := ⟨2014, 12, 31⟩, kanWaarderen := false } : Patient).persoonVanLid2Of3 ⟨2026, 12, 31⟩ = true ∧
    ({ geboren := ⟨2015, 1, 1⟩, kanWaarderen := false } : Patient).persoonVanLid2Of3 ⟨2026, 12, 31⟩ = false ∧
    ({ geboren := ⟨2010, 1, 1⟩ } : Patient).persoonVanLid2Of3 ⟨2026, 12, 31⟩ = false := by decide +kernel

/-- Art. 7:451: de ingrijpende verrichtingen waarvan de hulpverlener op verzoek van de patiënt "in ieder geval" schriftelijk vastlegt dat deze toestemming gaf. Beslist een vertegenwoordiger in zijn plaats, dan geldt de plicht
jegens hem (7:465) en gaat het om zijn toestemming. -/
@[artikel "7:451"]
def art7_451_vastleggen (verzoek : Bool) (verrichtingen : List Toestemmingsvraag) : List Toestemmingsvraag :=
  if verzoek then verrichtingen.filter fun t => t.ingrijpend && (if (t.patient.toestemmingVan t.op).1 then t.antwoordPatient == .gegeven else !t.antwoordVertegenwoordiger.isEmpty && t.antwoordVertegenwoordiger.all (· == .gegeven)) else []

/-- **Op verzoek komt de toestemming voor een ingreep op papier; voor een kleine verrichting hoeft dat niet.** -/
theorem art7_451_ingrijpend : let t := { operatieKind with antwoordPatient := .gegeven }
    art7_451_vastleggen true [t, { t with ingrijpend := false }, operatieKind] = [t] ∧ art7_451_vastleggen false [t] = [] ∧
    art7_451_vastleggen true [{ operatieKind with patient := { geboren := ⟨2020, 1, 1⟩ }, antwoordVertegenwoordiger := [.gegeven, .geweigerd] }] = [] ∧
    art7_451_vastleggen true [{ operatieDement with antwoordVertegenwoordiger := [.gegeven] }, operatieDement] = [{ operatieDement with antwoordVertegenwoordiger := [.gegeven] }] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
