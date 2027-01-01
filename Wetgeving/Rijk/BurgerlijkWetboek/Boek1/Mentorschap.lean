import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind

/-!
# Burgerlijk Wetboek Boek 1, titel 20: mentorschap (art. 1:450–1:462)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Verzoekers, benoeming, begin, toezicht en einde staan in `Beschermingsmaatregelen.lean`; art. 1:456 en 1:454 lid 2 staan bij de gelijke regels in `Beschermingsbewind.lean`. `Curatele.lean` rekent met art. 1:453 (art. 1:381 lid 4).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:450 lid 1: mentorschap als een meerderjarige door zijn toestand zijn belangen "van niet-vermogensrechtelijke aard" niet goed kan waarnemen, of daarin wordt bemoeilijkt. Bij een minderjarige kan het alleen vooruit (lid 2, `Beschermingsmaatregel.kanVoor`). -/
@[artikel "1:450" 1]
def art1_450_kan (meerderjarig toestand nietInStaat bemoeilijkt : Bool) : Bool := meerderjarig && toestand && (nietInStaat || bemoeilijkt)

/-- **De drempel voor een mentor ligt lager dan die voor een bewindvoerder**: "bemoeilijkt wordt" volstaat, terwijl art. 1:431 vraagt dat iemand "niet in staat is ten volle" zijn belangen waar te nemen. -/
theorem art1_450_drempel (t n b : Bool) : art1_450_kan true true false true = true ∧ ({ gronden := [.toestand], nietInStaat := false } : Bewindsverzoek).kan = false ∧ art1_450_kan false t n b = false ∧ art1_450_kan true false n b = false := by
  cases t <;> cases n <;> cases b <;> decide

/-- Waar een handeling over gaat. -/
@[artikel "1:453" 1, artikel "1:453" 4, artikel "1:458"]
inductive Zorgaangelegenheid where
  /-- Verzorging, verpleging, behandeling of begeleiding. -/
  | zorg
  /-- Andere persoonlijke zaken; de mentor geeft raad en waakt (lid 4). -/
  | anderPersoonlijk
  | vermogen
  deriving DecidableEq, Repr

/-- Wat mentorschap met iemands bevoegdheid doet. -/
@[artikel "1:453" 1, artikel "1:453" 2, artikel "1:453" 3, artikel "1:458"]
structure Mentorhandeling where
  over : Zorgaangelegenheid
  rechtshandeling : Bool
  /-- De mentor geeft toestemming om het zelf te doen (lid 2). -/
  toestemmingMentor : Bool := false
  /-- Lid 1: uit een wet of verdrag volgt dat de betrokkene toch bevoegd is, zoals bij een patiënt die zijn belangen ter zake kan waarderen (art. 7:450 lid 1 en 7:465 lid 2). `Boek7/BehandelingToestemming.lean` rekent daarmee (`art7_450_naastMentor`). -/
  bevoegdDoorWet : Bool := false
  /-- Lid 2: een wet of verdrag sluit vertegenwoordiging uit. Dat maakt de betrokkene nog niet zelf bevoegd. -/
  vertegenwoordigingUitgesloten : Bool := false
  /-- Lid 3: de aard van een andere handeling dan een rechtshandeling laat niet toe dat de mentor in de plaats treedt. -/
  hoogstpersoonlijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:453 lid 1 en 2: laat het mentorschap de betrokkene deze handeling zelf verrichten? -/
@[artikel "1:453" 1, artikel "1:453" 2]
def Mentorhandeling.betrokkeneBevoegd (h : Mentorhandeling) : Bool := h.over != .zorg || !h.rechtshandeling || h.toestemmingMentor || h.bevoegdDoorWet

/-- Art. 1:453 lid 2 en 3: treedt de mentor op? Bij een rechtshandeling als vertegenwoordiger, bij een andere handeling in plaats van de betrokkene. -/
@[artikel "1:453" 2, artikel "1:453" 3]
def Mentorhandeling.mentorBevoegd (h : Mentorhandeling) : Bool := h.over == .zorg && if h.rechtshandeling then !h.vertegenwoordigingUitgesloten else !h.hoogstpersoonlijk

/-- **Sluit een wet vertegenwoordiging uit, dan kan niemand het contract sluiten**: de mentor niet, en de betrokkene alleen met toestemming of als de wet hem bevoegd maakt. Voor feitelijke zorg telt alleen de aard van de handeling. -/
theorem art1_453_uitgesloten (b : Bool) : ({ over := .zorg, rechtshandeling := true, vertegenwoordigingUitgesloten := true } : Mentorhandeling).mentorBevoegd = false ∧
    ({ over := .zorg, rechtshandeling := true, vertegenwoordigingUitgesloten := true } : Mentorhandeling).betrokkeneBevoegd = false ∧
    ({ over := .zorg, rechtshandeling := true, bevoegdDoorWet := true } : Mentorhandeling).betrokkeneBevoegd = true ∧
    ({ over := .zorg, rechtshandeling := false, bevoegdDoorWet := b, vertegenwoordigingUitgesloten := b } : Mentorhandeling).mentorBevoegd = true ∧
    ({ over := .zorg, rechtshandeling := false, hoogstpersoonlijk := true } : Mentorhandeling).mentorBevoegd = false := by cases b <;> decide

/-- Art. 1:458: kan een bewindvoerder hier optreden? In zorgzaken alleen als hij ook mentor is; over vermogen als het goed onder zijn bewind staat (art. 1:438 lid 1 en 1:441 lid 1). Andere persoonlijke zaken horen niet bij zijn taak. -/
@[artikel "1:458"]
def Zorgaangelegenheid.bewindvoerderBevoegd (a : Zorgaangelegenheid) (tevensMentor goedOnderBewind : Bool) : Bool := match a with
  | .zorg => tevensMentor
  | .anderPersoonlijk => false
  | .vermogen => goedOnderBewind

/-- **Een mentor gaat niet over geld, en een bewindvoerder niet over zorg.** Wie beide nodig heeft, krijgt twee maatregelen of curatele. Het mentorschap laat de betrokkene vrij over zijn geld te beslissen; staat het onder bewind, dan geldt art. 1:438. -/
theorem art1_453_gescheiden (h : Mentorhandeling) (g : Bool) : { h with over := .vermogen }.mentorBevoegd = false ∧ { h with over := .vermogen }.betrokkeneBevoegd = true ∧
    Zorgaangelegenheid.zorg.bewindvoerderBevoegd false g = false ∧ Zorgaangelegenheid.zorg.bewindvoerderBevoegd true g = true ∧ Zorgaangelegenheid.vermogen.bewindvoerderBevoegd false true = true ∧ Zorgaangelegenheid.anderPersoonlijk.bewindvoerderBevoegd g g = false := by
  refine ⟨by simp [Mentorhandeling.mentorBevoegd], by simp [Mentorhandeling.betrokkeneBevoegd], rfl, rfl, rfl, rfl⟩

/-- Wat een mentor doet. -/
@[artikel "1:453" 2, artikel "1:453" 3, artikel "1:453" 4]
inductive Mentortaak where
  /-- Lid 2 en 3: vertegenwoordigen of in de plaats treden, voor zover hij bevoegd is. -/
  | optreden
  /-- Lid 4: raad geven en over de belangen waken. -/
  | raadEnWaken
  deriving DecidableEq, Repr

/-- Art. 1:453 lid 2–4: optreden alleen in de zorg; raad geven en waken "in hem betreffende aangelegenheden van niet-vermogensrechtelijke aard". -/
@[artikel "1:453" 2, artikel "1:453" 3, artikel "1:453" 4]
def Zorgaangelegenheid.mentortaken : Zorgaangelegenheid → List Mentortaak
  | .zorg => [.optreden, .raadEnWaken]
  | .anderPersoonlijk => [.raadEnWaken]
  | .vermogen => []

/-- **Over een vriendschap of een verhuizing mag een mentor raad geven, maar niet beslissen**, voor zover het geen zorg is. Waar hij niet kan optreden, is hij ook nooit bevoegd. -/
theorem art1_453_raad (h : Mentorhandeling) : Zorgaangelegenheid.anderPersoonlijk.mentortaken = [.raadEnWaken] ∧ Zorgaangelegenheid.vermogen.mentortaken = [] ∧ (h.over.mentortaken.contains .optreden = false → h.mentorBevoegd = false) := by
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨o, _, _, _, _, _⟩ := h
  cases o <;> simp [Zorgaangelegenheid.mentortaken, Mentorhandeling.mentorBevoegd]

/-- Art. 1:453 lid 5 (en 1:381 lid 4 voor curatele): verzet de betrokkene zich in de zorg tegen iets ingrijpends, dan mag het alleen als het kennelijk nodig is om ernstig nadeel voor hem te voorkomen. -/
@[artikel "1:453" 5, artikel "1:381" 4]
def Mentorhandeling.magDoorgaan (h : Mentorhandeling) (ingrijpend verzet kennelijkNodigTegenErnstigNadeel : Bool) : Bool := h.over != .zorg || !(ingrijpend && verzet) || kennelijkNodigTegenErnstigNadeel

/-- **Ook wie onbevoegd is, kan een operatie tegenhouden.** Lid 5 vraagt geen wilsbekwaamheid of bevoegdheid, alleen verzet; het geldt voor rechtshandelingen en voor feitelijke zorg. -/
theorem art1_453_verzet (h : Mentorhandeling) (z : h.over = .zorg) (i v : Bool) : h.magDoorgaan true true false = false ∧ h.magDoorgaan true true true = true ∧ h.magDoorgaan i false v = true ∧ h.magDoorgaan false v false = true := by
  cases i <;> cases v <;> simp [Mentorhandeling.magDoorgaan, z]

/-- Art. 1:453a: het gezag over kinderen. Een mentorschap neemt het niet weg, tenzij de rechter art. 1:246 van toepassing verklaart, bij de instelling of later. -/
@[artikel "1:453a" 1, artikel "1:453a" 2]
def onbevoegdTotGezagDoor (m : Beschermingsmaatregel) (rechterVerklaart246 : Bool) : Bool := match m with
  | .curatele => true
  | .bewind => false
  | .mentorschap => rechterVerklaart246

/-- **Een ouder onder curatele verliest het gezag vanzelf, onder mentorschap alleen als de rechter het zegt, onder bewind nooit.** -/
theorem art1_453a_gezag : [Beschermingsmaatregel.curatele, .mentorschap, .bewind].map (onbevoegdTotGezagDoor · false) = [true, false, false] := by decide

/-- Art. 1:453a: kan de rechter art. 1:246 van toepassing verklaren? Alleen als hij het noodzakelijk acht: bij de instelling, of later op verzoek van de mentor, het openbaar ministerie of een ander die het mentorschap kan vragen, of ambtshalve. -/
@[artikel "1:453a" 1, artikel "1:453a" 2]
def art1_453a_kan (noodzakelijk bijInstelling : Bool) (door : Initiatief) : Bool := noodzakelijk && (bijInstelling || door.mag .mentorschap .toestand)

/-- **Een schoonmoeder kan niet vragen het gezag stil te leggen, de mentor wel**, en zonder noodzaak kan niemand het. -/
theorem art1_453a_wie (v : Verwantschap) (b : Bool) (d : Initiatief) : art1_453a_kan true false (.verzoeker (.aanverwant v)) = false ∧ art1_453a_kan true false .beschermer = true ∧ art1_453a_kan true false (.verzoeker .openbaarMinisterie) = true ∧
    art1_453a_kan false b d = false := by
  refine ⟨by simp [art1_453a_kan, Initiatief.mag, Beschermingsmaatregel.magVerzoeken], rfl, rfl, rfl⟩

/-- Art. 1:453a lid 1 met 1:246: is iemand op deze dag onbevoegd tot het gezag, ook gelet op zijn mentorschap? `maatregelen`: met de beslissing van de rechter over art. 1:246. `stoornis` en `tijdelijk`: zijn geestvermogens maken gezag onmogelijk, en of
dat tijdelijk is; een blijvende stoornis maakt hem al volgens art. 1:246 zelf onbevoegd, zonder die beslissing. -/
@[artikel "1:453a" 1]
def art1_453a_onbevoegd (geboren op : Datum) (maatregelen : List (LopendeMaatregel × Bool)) (stoornis tijdelijk : Bool) (curatelen : List Curatele := []) : Bool :=
  art1_246_onbevoegd geboren op curatelen (stoornis := stoornis) (tijdelijk := tijdelijk) || maatregelen.any fun (l, verklaard) => l.looptOp op.nr && onbevoegdTotGezagDoor l.soort verklaard

/-- **Met een verklaring van de rechter kan een ouder onder mentorschap het gezag niet uitoefenen, zolang het mentorschap loopt.** Zonder die verklaring geldt alleen art. 1:246 zelf. -/
theorem art1_453a_mentorschap : let m : LopendeMaatregel := { soort := .mentorschap, vanaf := Datum.nr ⟨2024, 1, 1⟩, tot := some (Datum.nr ⟨2025, 1, 1⟩) }
    art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 2, 9⟩ [(m, true)] false false = true ∧ art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 2, 9⟩ [(m, false)] false false = false ∧
      art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2025, 1, 1⟩ [(m, true)] false false = false ∧ art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 2, 9⟩ [({ m with soort := .bewind }, false), (m, true)] false false = true := by decide +kernel

/-- **Kan een ouder door een blijvende stoornis het gezag niet uitoefenen, dan is hij onbevoegd, ook als de rechter bij het mentorschap niets over het gezag zei**; is de stoornis tijdelijk, dan niet. Is zijn curatele in hoger beroep vernietigd, dan telt die niet meer mee. -/
theorem art1_453a_stoornis (g op : Datum) (l : List (LopendeMaatregel × Bool)) (c : List Curatele) : art1_453a_onbevoegd g op l true false c = true ∧
    (let m : LopendeMaatregel := { soort := .mentorschap, vanaf := Datum.nr ⟨2024, 1, 1⟩ }
     let c : Curatele := { uitgesproken := Datum.nr ⟨2024, 1, 1⟩, vernietigd := some (Datum.nr ⟨2024, 2, 1⟩) }
     art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 2, 9⟩ [(m, false)] true true = false ∧ art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 2, 9⟩ [(c.alsMaatregel, false)] false false [c] = false ∧
       art1_453a_onbevoegd ⟨1990, 1, 1⟩ ⟨2024, 1, 31⟩ [(c.alsMaatregel, false)] false false = true) := by
  refine ⟨by simp [art1_453a_onbevoegd, art1_246_onbevoegd], by decide +kernel⟩

/-- Wat de mentor tegenover de betrokkene moet. -/
@[artikel "1:454" 1, artikel "1:381" 4]
inductive Mentorplicht where
  /-- Hem "zo veel mogelijk" bij zijn taak betrekken. -/
  | betrekken
  /-- Bevorderen dat hij handelingen zelf verricht. -/
  | zelfLatenHandelen
  /-- "De zorg van een goed mentor." -/
  | goedMentor
  deriving DecidableEq, Repr

/-- Art. 1:454 lid 1 (voor de curator via art. 1:381 lid 4). Alleen dat hij zelf handelt, hangt ervan af of hij "tot een redelijke waardering van zijn belangen ter zake in staat kan worden geacht". -/
@[artikel "1:454" 1, artikel "1:381" 4]
def art1_454_plichten (redelijkeWaardering : Bool) : List Mentorplicht := [.betrekken, .goedMentor] ++ if redelijkeWaardering then [.zelfLatenHandelen] else []

/-- **Ook wie zijn belangen niet meer kan overzien, wordt bij beslissingen betrokken**; alleen hoeft de mentor hem dan niet zelf te laten handelen. -/
theorem art1_454_betrekken (r : Bool) : (art1_454_plichten r).contains .betrekken = true ∧ (art1_454_plichten r).contains .goedMentor = true ∧ (art1_454_plichten r).contains .zelfLatenHandelen = r := by cases r <;> decide

/-- Art. 1:455: de betrokkene staat in voor de schulden die de mentor namens hem maakt, zoals bij bewind (art. 1:442 lid 2); voor wat een mentor buiten zijn hoedanigheid doet, staat hij niet in. Voor zijn fouten geldt art. 6:172 (`Samenhang/FoutVanVertegenwoordiger.lean`). -/
@[artikel "1:455"]
def art1_455_aansprakelijk (inHoedanigheid namensBetrokkene : Bool) : Bool := art1_442_aansprakelijk inHoedanigheid namensBetrokkene

/-- Door wie de rechtshandeling is verricht, of tot wie zij was gericht. -/
@[artikel "1:457" 1, artikel "1:457" 2, artikel "1:457" 3]
inductive Onbevoegde where
  | betrokkene
  | mentor
  deriving DecidableEq, Repr

/-- Wat er vaststaat over de bevoegdheid volgens art. 1:453. -/
@[artikel "1:457" 2]
inductive Bevoegdheidsbewijs where
  | bevoegd
  | onbevoegd
  /-- Niemand kan het bewijzen, bijvoorbeeld of de mentor toestemming gaf. -/
  | onbewezen
  deriving DecidableEq, Repr

/-- Art. 1:457: is de rechtshandeling vernietigbaar? Alleen als zij in strijd is met art. 1:453, en tegenover een wederpartij die het mentorschap (bij de betrokkene) of de onbevoegdheid (bij de mentor) kende of had behoren te kennen. Bij de betrokkene geldt dan een vermoeden: hij "wordt
vermoed onbevoegd te zijn geweest", zodat de wederpartij het tegendeel moet bewijzen; bij de mentor niet. -/
@[artikel "1:457" 1, artikel "1:457" 2, artikel "1:457" 3]
def Onbevoegde.vernietigbaar (o : Onbevoegde) (b : Bevoegdheidsbewijs) (kendeOfHadMoetenKennen : Bool) : Bool := kendeOfHadMoetenKennen && match o with
  | .betrokkene => b != .bevoegd
  | .mentor => b == .onbevoegd

/-- Wat vaststaat als alle feiten bekend zijn. -/
@[artikel "1:453" 1, artikel "1:453" 2, artikel "1:457" 1]
def Mentorhandeling.bewijs (h : Mentorhandeling) (o : Onbevoegde) : Bevoegdheidsbewijs :=
  if (match o with | .betrokkene => h.betrokkeneBevoegd | .mentor => h.mentorBevoegd) then .bevoegd else .onbevoegd

/-- **Koopt iemand met een mentor een fiets, dan is die koop niet aantastbaar, ook al weet de winkelier van het mentorschap**; een zorgcontract wel, tenzij de mentor het goedvond. -/
theorem art1_457_fiets (k : Bool) : Onbevoegde.betrokkene.vernietigbaar (({ over := .vermogen, rechtshandeling := true } : Mentorhandeling).bewijs .betrokkene) k = false ∧
    Onbevoegde.betrokkene.vernietigbaar (({ over := .zorg, rechtshandeling := true, toestemmingMentor := true } : Mentorhandeling).bewijs .betrokkene) k = false ∧
    Onbevoegde.betrokkene.vernietigbaar (({ over := .zorg, rechtshandeling := true } : Mentorhandeling).bewijs .betrokkene) k = k ∧
    Onbevoegde.mentor.vernietigbaar (({ over := .vermogen, rechtshandeling := true } : Mentorhandeling).bewijs .mentor) k = k ∧
    Onbevoegde.mentor.vernietigbaar (({ over := .zorg, rechtshandeling := true } : Mentorhandeling).bewijs .mentor) k = false := by cases k <;> decide

/-- **Weet niemand meer of de mentor toestemming gaf, dan verliest de zorgverlener die van het mentorschap wist of moest weten.** Bij een handeling van de mentor zelf is het andersom. -/
theorem art1_457_vermoeden : Onbevoegde.betrokkene.vernietigbaar .onbewezen (kendeOfBehoordeTeKennen false true) = true ∧ Onbevoegde.mentor.vernietigbaar .onbewezen (kendeOfBehoordeTeKennen false true) = false ∧
    Onbevoegde.betrokkene.vernietigbaar .onbewezen (kendeOfBehoordeTeKennen false false) = false := by decide

/-- Hoe het mentorschap of de taak van de mentor eindigde. -/
@[artikel "1:459" 4]
inductive Mentoreinde where
  /-- De tijd waarvoor het was ingesteld, is verstreken. -/
  | tijdsduurVerstreken
  | opgeheven
  /-- Anders, zoals door curatele of ontslag van de mentor. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:459 lid 4: aan wie de mentor aan het einde schriftelijk verslag doet: aan zijn opvolger als die er is, aan de kantonrechter, en aan de betrokkene als het mentorschap door tijdsverloop of opheffing eindigt. Desgevraagd verslag, verschijnen en inlichtingen (lid 1) staan in
`Beschermingsmaatregel.toezicht`. -/
@[artikel "1:459" 4]
def Mentoreinde.eindverslagAan (e : Mentoreinde) (opvolger : Bool) : List Verantwoordingsontvanger :=
  (if opvolger then [.opvolger] else []) ++ [.kantonrechter] ++ if e == .anders then [] else [.betrokkene]

/-- **De kantonrechter krijgt altijd een eindverslag, de betrokkene alleen als het mentorschap zelf afloopt of wordt opgeheven.** Wordt de mentor ontslagen, dan gaat het naar zijn opvolger. -/
theorem art1_459_eindverslag (e : Mentoreinde) (o : Bool) : (e.eindverslagAan o).contains .kantonrechter = true ∧ (e.eindverslagAan o).contains .opvolger = o ∧ ((e.eindverslagAan o).contains .betrokkene = true ↔ e ≠ .anders) := by
  cases e <;> cases o <;> decide

/-- Art. 1:386 lid 1, 1:445 lid 4 en 1:459 lid 2: om de hoeveel jaar een vertegenwoordiger dit stuk overlegt. Alleen wie onder lid 7 van de benoemingsregels valt en het stuk toen moest overleggen; `none`: niet. De mentor hoeft de accountantsverklaring maar eens in de twee jaar. -/
@[artikel "1:386" 1, artikel "1:445" 4, artikel "1:459" 2]
def Beschermingsmaatregel.stukElke (m : Beschermingsmaatregel) (b : Beschermer) (s : Kwaliteitsstuk) : Option Nat :=
  if (m.vereisteStukken b).contains s then some (if m == .mentorschap && s == .accountantsverklaring then 2 else 1) else none

/-- De uiterste dag voor het volgende stuk. Alleen bij de mentor kan de kantonrechter per onderdeel "een ander tijdstip van overlegging bepalen" (art. 1:459 lid 2, derde zin). -/
@[artikel "1:386" 1, artikel "1:445" 4, artikel "1:459" 2]
def Beschermingsmaatregel.stukVoor (m : Beschermingsmaatregel) (b : Beschermer) (s : Kwaliteitsstuk) (vorige : Dag) (kantonrechter : Option Dag := none) : Option Dag :=
  (m.stukElke b s).map fun n => (if m == .mentorschap then kantonrechter else none).getD (Kalender.jarenLater vorige n)

/-- **Een stuk hoeft nooit vaker te worden gemaakt dan het bij een nieuwe benoeming nog meetelt**: de jaarlijkse of tweejaarlijkse plicht sluit precies aan op de twaalf en 24 maanden van art. 1:383, 1:435 en 1:452 lid 8. -/
theorem kwaliteitsstuk_aansluiting (m : Beschermingsmaatregel) (b : Beschermer) (s : Kwaliteitsstuk) (n : Nat) (h : m.stukElke b s = some n) : m.stukGeldigMaanden s = 12 * n := by
  simp only [Beschermingsmaatregel.stukElke] at h
  split at h
  · cases m <;> cases s <;> simp_all [Beschermingsmaatregel.stukGeldigMaanden] <;> omega
  · simp at h

/-- **Een zoon die alleen zijn moeder helpt, stuurt de rechter geen jaarlijkse stukken; een kantoor wel.** De kantonrechter kan alleen een mentor een ander tijdstip geven. -/
theorem stukVoor_wie (m : Beschermingsmaatregel) (z : Beschermer) (h : z.naaste = true) (s : Kwaliteitsstuk) (d e : Dag) : m.stukVoor z s d = none ∧
    (let k : Beschermer := { aantalPersonen := 20 }
     [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.stukElke k .accountantsverklaring) = [some 1, some 1, some 2] ∧ Beschermingsmaatregel.mentorschap.stukVoor k s d (some e) = some e ∧
       Beschermingsmaatregel.curatele.stukVoor k s d (some e) = Beschermingsmaatregel.curatele.stukVoor k s d) := by
  refine ⟨by simp [Beschermingsmaatregel.stukVoor, Beschermingsmaatregel.stukElke, Beschermingsmaatregel.vereisteStukken, Beschermer.kwaliteitseisen, h], by decide, by cases s <;> rfl, rfl⟩

/-- Art. 1:460 lid 1: mag de mentor deze kosten aan de betrokkene in rekening brengen? Alleen de "bij de vervulling van zijn taak noodzakelijk gemaakte". Zijn beloning (lid 2) volgt uit `beschermersbeloning`. -/
@[artikel "1:460" 1]
def art1_460_kosten (noodzakelijk gemaaktBijTaak : Bool) : Bool := noodzakelijk && gemaaktBijTaak

/-- **Reiskosten voor een bezoek mag de mentor rekenen, een eerste klas kaartje niet zomaar**: alleen wat nodig is, en alleen voor zijn taak. -/
theorem art1_460_reiskosten (b : Bool) : art1_460_kosten true true = true ∧ art1_460_kosten false b = false ∧ art1_460_kosten b false = false := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
