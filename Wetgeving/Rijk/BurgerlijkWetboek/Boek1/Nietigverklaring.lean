import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVoltrekking

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 5 en 6: nietigverklaring en bewijs van het huwelijk (art. 1:69–1:80)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie de rechter vraagt een huwelijk nietig te verklaren. -/
@[artikel "1:69" 1, artikel "1:69" 2, artikel "1:70" 1, artikel "1:75" 1]
inductive Nietigheidsverzoeker where
  /-- De echtgenoot die gestoord was, gedwongen was, dwaalde of te jong was. -/
  | getroffenEchtgenoot
  | andereEchtgenoot
  | bloedverwantRechteLijn (isOuder : Bool)
  /-- Art. 1:69 lid 1 onder c: ieder ander met een onmiddellijk rechtsbelang. -/
  | belanghebbende
  | openbaarMinisterie
  /-- Art. 1:69 lid 2: wie nog door een eerder huwelijk of partnerschap met een van beiden is verbonden. -/
  | eerderePartner
  /-- Art. 1:75: de derde die had moeten toestemmen, of bij art. 1:38 de curator. -/
  | toestemmingsgerechtigde
  deriving DecidableEq, Repr

/-- Waarom het huwelijk nietig zou zijn. -/
@[artikel "1:69" 1, artikel "1:70" 1, artikel "1:71" 1, artikel "1:71" 2, artikel "1:71a"]
inductive Nietigheidsgrond where
  | beletsel (b : Huwelijksbeletsel)
  /-- Art. 1:70: onbevoegde ambtenaar of te weinig getuigen. -/
  | vorm
  | dwang
  | dwaling
  | schijnhuwelijk
  deriving DecidableEq, Repr

/-- De feiten waarvan de bevoegdheid afhangt. -/
structure Nietigheidsfeiten where
  /-- Het huwelijk is al ontbonden. -/
  ontbonden : Bool := false
  /-- Art. 1:73: de stoornis is voorbij. -/
  stoornisVoorbij : Bool := false
  /-- Maanden samenwoning sinds het einde van de stoornis (art. 1:73), sinds de ontdekking van de dwaling, of zonder dwang (art. 1:71 lid 3). -/
  maandenSamengewoond : Nat := 0
  /-- Art. 1:74: de te jonge echtgenoot heeft op de dag van het verzoek de vereiste leeftijd. -/
  nuOudGenoeg : Bool := false
  /-- Art. 1:75: goedgekeurd, uitdrukkelijk of stilzwijgend. -/
  goedgekeurd : Bool := false
  /-- Art. 1:75: maanden sinds de toestemmingsgerechtigde het huwelijk kent. Dat wordt vermoed als het in Nederland is gesloten of ingeschreven (lid 2). -/
  maandenBekend : Nat := 0
  /-- Art. 1:70 lid 2: uiterlijk bezit van de huwelijkse staat en een akte van voltrekking. -/
  uiterlijkBezitEnAkte : Bool := false
  /-- Art. 1:71 lid 1: het openbaar ministerie heeft de echtgenoten gehoord of behoorlijk opgeroepen. -/
  echtgenotenGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:69 lid 1 en 2: wie zich in het algemeen op een beletsel kan beroepen. -/
@[artikel "1:69" 1, artikel "1:69" 2]
def art1_69_bevoegd (b : Huwelijksbeletsel) (f : Nietigheidsfeiten) : Nietigheidsverzoeker → Bool
  | .getroffenEchtgenoot | .andereEchtgenoot | .bloedverwantRechteLijn _ => true
  | .belanghebbende => f.ontbonden
  | .openbaarMinisterie => !f.ontbonden
  | .eerderePartner => b == .alGehuwd || b == .alGeregistreerd
  | .toestemmingsgerechtigde => false

/-- **Art. 1:69–1:76: kan deze persoon op deze grond nietigverklaring vragen?** De artikelen 1:73–1:75 zijn bijzondere regels bij art. 1:69. Een curatele op zichzelf, of een
huwelijk dat ongeluk brengt, is geen grond (art. 1:72). -/
@[artikel "1:69", artikel "1:70" 1, artikel "1:70" 2, artikel "1:71" 1, artikel "1:71" 2, artikel "1:71" 3, artikel "1:71a", artikel "1:73", artikel "1:74", artikel "1:75" 1,
  artikel "1:76"]
def art1_69_76_kanVragen (g : Nietigheidsgrond) (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) : Bool :=
  match g with
  | .beletsel .stoornis =>
      if f.stoornisVoorbij then v == .getroffenEchtgenoot && decide (f.maandenSamengewoond < 6) else art1_69_bevoegd .stoornis f v
  | .beletsel .leeftijd => !f.nuOudGenoeg && art1_69_bevoegd .leeftijd f v
  | .beletsel .toestemmingCurateleDrankOfDrugs | .beletsel .toestemmingCurateleToestand =>
      v == .toestemmingsgerechtigde && !f.goedgekeurd && decide (f.maandenBekend < 3)
  | .beletsel b => art1_69_bevoegd b f v
  | .vorm => match v with
      | .getroffenEchtgenoot | .andereEchtgenoot => !f.uiterlijkBezitEnAkte
      | .bloedverwantRechteLijn isOuder => isOuder
      | .openbaarMinisterie => true
      | _ => false
  | .dwang => match v with
      | .getroffenEchtgenoot => decide (f.maandenSamengewoond < 36)
      | .openbaarMinisterie => f.echtgenotenGehoord && decide (f.maandenSamengewoond < 36)
      | _ => false
  | .dwaling => v == .getroffenEchtgenoot && decide (f.maandenSamengewoond < 6)
  | .schijnhuwelijk => v == .openbaarMinisterie

/-- Art. 1:75 lid 2: kennis van het huwelijk wordt vermoed als het hier is gesloten of ingeschreven. -/
@[artikel "1:75" 2]
def art1_75_lid2_vermoedBekend (inNederlandVoltrokken ingeschreven tegenbewijs : Bool) : Bool := (inNederlandVoltrokken || ingeschreven) && !tegenbewijs

/-- **Dreigend ongeluk stopt een huwelijk wel vooraf, niet achteraf** (art. 1:51 lid 2 tegenover art. 1:72): de broer mag stuiten, maar voor nietigverklaring bestaat de grond
niet. Art. 1:72 sluit die grond uit; een ontbrekende toestemming (art. 1:75) blijft er wel een. -/
@[artikel "1:72"]
theorem art1_72_alleenVooraf : (Opposant.bloedverwant ⟨1, 1⟩).magStuiten .ongeluk false = true ∧
    art1_69_76_kanVragen (.beletsel .toestemmingCurateleToestand) {} .toestemmingsgerechtigde = true := by decide

/-- **Een broer mag een verboden huwelijk van zijn zus stuiten, maar het na de sluiting niet laten vernietigen** zolang het bestaat: art. 1:69 noemt alleen bloedverwanten in de
rechte lijn; hij is hoogstens belanghebbende na de ontbinding. -/
theorem art1_69_broer (f : Nietigheidsfeiten) (h : f.ontbonden = false) :
    (Opposant.bloedverwant ⟨1, 1⟩).magStuiten (.beletsel .naasteVerwant) false = true ∧
      art1_69_76_kanVragen (.beletsel .naasteVerwant) f .belanghebbende = false := by
  simp [Opposant.magStuiten, Verwantschap.broerOfZus, Verwantschap.rechteLijn, art1_69_76_kanVragen, art1_69_bevoegd, h]

/-- **Een kindhuwelijk is na de achttiende verjaardag niet meer aan te tasten wegens de leeftijd**, door niemand. Gold toen dwang, dan blijft die weg open. -/
theorem art1_74_naAchttien (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) (h : f.nuOudGenoeg = true) :
    art1_69_76_kanVragen (.beletsel .leeftijd) f v = false := by simp [art1_69_76_kanVragen, h]

/-- Tegen een schijnhuwelijk kan alleen het openbaar ministerie op; ook de bedrogen echtgenoot niet. -/
theorem art1_71a_alleenOM (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) (h : art1_69_76_kanVragen .schijnhuwelijk f v = true) :
    v = .openbaarMinisterie := by simpa [art1_69_76_kanVragen] using h

/-! ## Gevolgen (art. 1:77) -/

/-- Voor wie het gevolg telt. -/
@[artikel "1:77" 2]
inductive Betrokkene where
  | kind
  | echtgenoot (teGoederTrouw : Bool)
  /-- Een derde die te goeder trouw vóór de inschrijving rechten kreeg, of niet. -/
  | derde (teGoederTrouwRechtVerkregen : Bool)
  deriving DecidableEq, Repr

/-- Hoe de nietigverklaring werkt. -/
@[artikel "1:77" 1, artikel "1:77" 2]
inductive Nietigheidsgevolg where
  /-- Alsof er nooit een huwelijk was. -/
  | terugwerkend
  | alsEchtscheiding
  deriving DecidableEq, Repr

/-- Art. 1:77: zodra de beschikking onherroepelijk is, werkt zij terug tot de trouwdag, behalve voor de kinderen en voor wie te goeder trouw was. -/
@[artikel "1:77" 1, artikel "1:77" 2]
def Betrokkene.gevolg : Betrokkene → Nietigheidsgevolg
  | .kind | .echtgenoot true | .derde true => .alsEchtscheiding
  | _ => .terugwerkend

/-- Art. 1:77 lid 2 onder b: ook een echtgenoot te goeder trouw krijgt geen gemeenschap van goederen als de ander al getrouwd of geregistreerd was. -/
@[artikel "1:77" 2]
def art1_77_gemeenschap (teGoederTrouw wegensEerdereRelatie : Bool) : Bool := (Betrokkene.echtgenoot teGoederTrouw).gevolg == .alsEchtscheiding && !wegensEerdereRelatie

/-- **Kinderen uit een bigaam huwelijk houden hun ouders; de bedrogen echtgenoot verliest de gemeenschap.** -/
theorem art1_77_bigamie : Betrokkene.kind.gevolg = .alsEchtscheiding ∧ art1_77_gemeenschap true true = false := by decide

/-! ## Bewijs (art. 1:78–1:80) -/

/-- Art. 1:78 en 1:79: een in Nederland gesloten huwelijk wordt bewezen met de huwelijksakte of de akte van omzetting. Alleen als het register of de akte ontbreekt, kan het met getuigen
of stukken, en dan moet er uiterlijk bezit van de huwelijkse staat zijn. -/
@[artikel "1:78", artikel "1:79"]
def art1_78_79_bewezen (akte registerOfAkteOntbreekt uiterlijkBezit getuigenOfBescheiden : Bool) : Bool :=
  akte || (registerOfAkteOntbreekt && uiterlijkBezit && getuigenOfBescheiden)

/-- Art. 1:80: heeft een kind uiterlijk bezit van staat, dan bewijst het openlijk samenleven van zijn ouders "als man en vrouw" dat het uit een huwelijk is geboren. -/
@[artikel "1:80"]
def art1_80_uitHuwelijk (kindBezitVanStaat oudersOpenlijkAlsManEnVrouw : Bool) : Bool := kindBezitVanStaat && oudersOpenlijkAlsManEnVrouw

end Wetgeving.BurgerlijkWetboek
