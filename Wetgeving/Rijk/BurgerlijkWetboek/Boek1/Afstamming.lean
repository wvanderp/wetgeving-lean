import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 1, titel 11: afstamming (art. 1:197–1:212)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Geboortesituatie.tweedeOuder` rekent uit wie door de geboorte zelf naast de geboortemoeder ouder wordt. Daarna volgen de wegen om dat
ouderschap weg te nemen (ontkenning), te vestigen (erkenning, vaststelling) en een erkenning te vernietigen, elk met zijn termijn. Bij `Aantasting` komen de grond en de termijn van een ontkenning of
vernietiging samen, ook voor de nabestaanden. Een laatste dag `none` betekent dat er (nog) geen termijn loopt. De bijdrage van art. 1:208 staat in `Levensonderhoud.lean`.
Een termijn "binnen een jaar na" loopt tot en met dezelfde datum een jaar later; de Algemene termijnenwet verlengt termijnen van een jaar niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:197: een kind, zijn ouders en hun bloedverwanten staan in familierechtelijke betrekking "tot elkaar": langs banden die als geboorte tellen, en niet tot zichzelf. -/
@[artikel "1:197"]
def art1_197_familierechtelijkeBetrekking (s : Stamboom) (a b : Nat) : Bool := a != b && (s.verwantschap a b).isSome

/-- Niemand staat in familierechtelijke betrekking tot zichzelf, broer en zus wel tot elkaar. -/
theorem art1_197_elkaar (s : Stamboom) (a : Nat) : art1_197_familierechtelijkeBetrekking s a a = false ∧
    art1_197_familierechtelijkeBetrekking [⟨1, 2, .geboorte⟩, ⟨1, 3, .adoptie⟩] 2 3 = true := ⟨by simp [art1_197_familierechtelijkeBetrekking], by decide +kernel⟩

/-- **De verwekker is geen familie van zijn kind** zolang hij het niet erkent en de rechter niets vaststelt; na erkenning wel. Voor het huwelijksbeletsel van art. 1:41 maakt dat niet uit. -/
theorem art1_197_verwekker :
    art1_197_familierechtelijkeBetrekking [⟨1, 2, .alleenBiologisch⟩] 1 2 = false ∧
      art1_197_familierechtelijkeBetrekking [⟨1, 2, .erkenning⟩] 1 2 = true ∧
      (Stamboom.kortste [⟨1, 2, .alleenBiologisch⟩] 1 2).any (art1_41_verboden · false false) = true := by decide +kernel

/-! ## Ouder door geboorte (art. 1:198 en 1:199) -/

/-- Een echtgenoot of geregistreerde partner van de vrouw uit wie het kind is geboren. -/
inductive Moederspartner where
  | man
  | vrouw
  deriving DecidableEq, Repr

/-- De verklaring van het College donorgegevens kunstmatige bevruchting. -/
@[artikel "1:198" 1, artikel "1:227" 4]
structure Donorverklaring where
  /-- Eruit blijkt "dat de identiteit van de donor aan de vrouw bij wie de kunstmatige donorbevruchting heeft plaatsgevonden onbekend is". -/
  donorOnbekend : Bool
  /-- Overgelegd "bij de aangifte van de geboorte" aan de ambtenaar van de burgerlijke stand (art. 1:198 lid 1 onder b). -/
  bijAangifte : Bool := false
  /-- Overgelegd bij het verzoek tot adoptie (art. 1:227 lid 4). -/
  bijAdoptieverzoek : Bool := false
  deriving DecidableEq, Repr

/-- Een kunstmatige donorbevruchting als bedoeld in art. 1 onder c van de Wet donorgegevens kunstmatige bevruchting, waardoor het kind is verwekt. -/
@[artikel "1:198" 1, artikel "1:227" 4]
structure Donorbevruchting where
  dag : Dag
  /-- Sub 1: met "zaadcellen van een ander dan de echtgenoot", partner of levensgezel van de vrouw. -/
  zaadVanDonor : Bool := true
  /-- Sub 2: met "eicellen van een andere vrouw". Dat kan samengaan met zaad van een donor, bijvoorbeeld als de ene vrouw het kind draagt uit een eicel van de andere. -/
  eicelVanAnder : Bool := false
  verklaring : Option Donorverklaring := none
  deriving DecidableEq, Repr

/-- Art. 1:198 lid 1 onder b: maakt deze bevruchting de echtgenote of partner moeder? Alleen "als bedoeld in artikel 1, onder c, sub 1" (zaadcellen van een donor), met een verklaring over een onbekende donor die bij de geboorteaangifte is overgelegd. Of er ook een eicel van een ander is gebruikt,
maakt niet uit. -/
@[artikel "1:198" 1]
def Donorbevruchting.maaktMoeder (d : Donorbevruchting) : Bool := d.zaadVanDonor && d.verklaring.any fun v => v.donorOnbekend && v.bijAangifte

/-- De partner van de geboortemoeder die vóór de geboorte is overleden. -/
structure OverledenPartner where
  wie : Moederspartner
  overleden : Dag
  /-- De dag sinds wanneer zij van tafel en bed gescheiden waren of zonder onderbreking gescheiden leefden; `none`: geen van beide. -/
  gescheidenSinds : Option Dag := none
  /-- De dag waarop de moeder bij de ambtenaar van de burgerlijke stand verklaart dat de overledene niet de andere ouder is; daarvan komt een akte. -/
  verklaring : Option Dag := none
  deriving DecidableEq, Repr

/-- De omstandigheden rond een geboorte. -/
@[artikel "1:198" 1, artikel "1:198" 2, artikel "1:199"]
structure Geboortesituatie where
  geboren : Dag
  /-- De echtgenoot of geregistreerde partner op het tijdstip van de geboorte. -/
  partner : Option Moederspartner := none
  overledenPartner : Option OverledenPartner := none
  donorbevruchting : Option Donorbevruchting := none
  deriving DecidableEq, Repr

/-- De ouder naast de geboortemoeder. -/
inductive TweedeOuder where
  | overledene (p : Moederspartner)
  | huidige (p : Moederspartner)
  deriving DecidableEq, Repr

/-- Wie die ouder is. -/
def TweedeOuder.wie : TweedeOuder → Moederspartner
  | .overledene p | .huidige p => p

/-- Leefden zij gescheiden op de dag die telt? Bij een vrouw "op het tijdstip van de kunstmatige donorbevruchting" (art. 1:198 lid 2), bij een man "sedert de 306de dag voor de geboorte" (art. 1:199 onder b). -/
@[artikel "1:198" 2, artikel "1:199"]
def OverledenPartner.gescheiden (o : OverledenPartner) (g : Geboortesituatie) : Bool := o.gescheidenSinds.any fun s => match o.wie with
  | .man => decide (s + 306 ≤ g.geboren)
  | .vrouw => g.donorbevruchting.any fun d => decide (s ≤ d.dag)

/-- Art. 1:198 lid 2 en 1:199 onder b: de verklaring telt alleen als zij gescheiden waren of leefden, en "binnen een jaar na de geboorte": niet ervoor en niet later. -/
@[artikel "1:198" 2, artikel "1:199"]
def OverledenPartner.uitgesloten (o : OverledenPartner) (g : Geboortesituatie) : Bool :=
  o.gescheiden g && o.verklaring.any fun d => decide (g.geboren ≤ d) && decide (d ≤ Kalender.jarenLater g.geboren 1)

/-- De overledene geldt als ouder. Een man: overleden binnen 306 dagen voor de geboorte. Een vrouw: overleden na de donorbevruchting, als die haar moeder maakt. -/
@[artikel "1:198" 1, artikel "1:199"]
def Geboortesituatie.overledeneIsOuder (g : Geboortesituatie) (o : OverledenPartner) : Bool :=
  !o.uitgesloten g && match o.wie with
    | .man => decide (g.geboren ≤ o.overleden + 306)
    | .vrouw => g.donorbevruchting.any fun d => d.maaktMoeder && decide (d.dag ≤ o.overleden)

/-- Art. 1:198 lid 1 onder b en 1:199 onder a en b: wie door de geboorte de tweede ouder is. De overledene gaat voor een nieuwe partner. Een
vrouwelijke partner wordt alleen zo moeder bij donorbevruchting met zaad van een onbekende donor; anders moet zij erkennen of adopteren. -/
@[artikel "1:198" 1, artikel "1:198" 2, artikel "1:199"]
def Geboortesituatie.tweedeOuder (g : Geboortesituatie) : Option TweedeOuder :=
  if g.overledenPartner.any g.overledeneIsOuder then g.overledenPartner.map (.overledene ·.wie)
  else match g.partner with
    | some .man => some (.huidige .man)
    | some .vrouw => if g.donorbevruchting.any (·.maaktMoeder) then some (.huidige .vrouw) else none
    | none => none

/-- **Een echtgenoot is vader zonder meer, een echtgenote pas met de verklaring over een onbekende donor.** Zonder die verklaring kan zij erkennen (onder c). -/
theorem art1_198_manEnVrouw (d : Dag) (b : Option Donorbevruchting) :
    ({ geboren := d, partner := some .man, donorbevruchting := b } : Geboortesituatie).tweedeOuder = some (.huidige .man) ∧
      (({ geboren := d, partner := some .vrouw, donorbevruchting := b } : Geboortesituatie).tweedeOuder = some (.huidige .vrouw) ↔ b.any (·.maaktMoeder) = true) := by
  refine ⟨rfl, ?_⟩
  cases h : b.any (·.maaktMoeder) <;> simp [Geboortesituatie.tweedeOuder, h]

/-- **De verklaring moet over een onbekende donor gaan en bij de aangifte liggen, en er moet zaad van een donor zijn gebruikt.** Komt zij later, is de donor bekend of was alleen de eicel van een ander, dan is de echtgenote niet door
de geboorte moeder. Draagt een vrouw een kind uit de eicel van haar echtgenote en zaad van een donor, dan is die echtgenote dat wel. -/
theorem art1_198_verklaring (d : Dag) (zaad eicel onbekend aangifte adoptie : Bool) :
    ({ dag := d, zaadVanDonor := zaad, eicelVanAnder := eicel, verklaring := some ⟨onbekend, aangifte, adoptie⟩ } : Donorbevruchting).maaktMoeder = (zaad && onbekend && aangifte) ∧
      ({ dag := d, zaadVanDonor := zaad, eicelVanAnder := eicel } : Donorbevruchting).maaktMoeder = false ∧
      ({ geboren := d + 270, partner := some .vrouw, donorbevruchting := some { dag := d, eicelVanAnder := true, verklaring := some { donorOnbekend := true, bijAangifte := true } } } : Geboortesituatie).tweedeOuder = some (.huidige .vrouw) := by
  cases zaad <;> cases onbekend <;> cases aangifte <;> exact ⟨rfl, rfl, rfl⟩

/-- **De 306 dagen gelden alleen voor een overleden man.** Overleed hij 307 dagen voor de geboorte, dan is hij geen vader; een overleden vrouw blijft moeder als de bevruchting voor haar dood was. -/
theorem art1_199_grens (d : Nat) :
    let b (dag : Dag) : Option Donorbevruchting := some { dag := dag, verklaring := some { donorOnbekend := true, bijAangifte := true } }
    ({ geboren := d + 306, overledenPartner := some ⟨.man, d, none, none⟩ } : Geboortesituatie).tweedeOuder = some (.overledene .man) ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.man, d, none, none⟩ } : Geboortesituatie).tweedeOuder = none ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.vrouw, d, none, none⟩, donorbevruchting := b d } : Geboortesituatie).tweedeOuder = some (.overledene .vrouw) ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.vrouw, d, none, none⟩, donorbevruchting := b (d + 1) } : Geboortesituatie).tweedeOuder = none ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.vrouw, d, none, none⟩, donorbevruchting := some { dag := d } } : Geboortesituatie).tweedeOuder = none := by
  simp [Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten, OverledenPartner.gescheiden, Donorbevruchting.maaktMoeder]

/-- **Hertrouwt een weduwe tijdens de zwangerschap, dan is haar overleden man de vader, tenzij zij apart leefden en zij dat op tijd verklaart.** Dan
schuift het vaderschap naar haar nieuwe man. -/
theorem art1_199_hertrouwd (d s : Nat) :
    ({ geboren := d + 200, partner := some .man, overledenPartner := some ⟨.man, d, some s, none⟩ } : Geboortesituatie).tweedeOuder = some (.overledene .man) ∧
      ({ geboren := Datum.nr ⟨2024, 1, 1⟩, partner := some .man,
         overledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, some (Datum.nr ⟨2023, 1, 1⟩), some (Datum.nr ⟨2024, 2, 9⟩)⟩ } : Geboortesituatie).tweedeOuder = some (.huidige .man) := by
  constructor
  · simp [Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten]
  · decide +kernel

/-- **De moeder kan pas na de geboorte verklaren, en tot een jaar later.** Een verklaring van tijdens de zwangerschap helpt niet: de overledene blijft vader. Geboren op 1 januari 2024. -/
theorem art1_199_verklaringNaGeboorte :
    let g (v : Datum) : Geboortesituatie :=
      { geboren := Datum.nr ⟨2024, 1, 1⟩, overledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, some (Datum.nr ⟨2023, 1, 1⟩), some v.nr⟩ }
    [(⟨2023, 12, 1⟩ : Datum), ⟨2023, 12, 31⟩, ⟨2024, 1, 1⟩, ⟨2025, 1, 1⟩, ⟨2025, 1, 2⟩].map (fun v => (g v).tweedeOuder.isSome) = [true, true, false, false, true] := by decide +kernel

/-- **Voor een overleden man telt of zij 306 dagen voor de geboorte al gescheiden leefden, voor een overleden vrouw de dag van de bevruchting.** Een dag later uit elkaar is te laat. -/
theorem art1_198_199_gescheiden (d : Nat) (b : Donorbevruchting) :
    let o (w : Moederspartner) (s : Dag) : OverledenPartner := { wie := w, overleden := d, gescheidenSinds := some s }
    let g : Geboortesituatie := { geboren := d + 306, donorbevruchting := some b }
    (o .man d).gescheiden g = true ∧ (o .man (d + 1)).gescheiden g = false ∧ (o .vrouw b.dag).gescheiden g = true ∧ (o .vrouw (b.dag + 1)).gescheiden g = false := by
  simp [OverledenPartner.gescheiden]

/-- **Zonder donorbevruchting wordt een overleden echtgenote geen moeder**: er is ook geen "tijdstip van de kunstmatige donorbevruchting" waarop zij gescheiden waren. Hertrouwde de weduwe met een man, dan is hij de vader. -/
theorem art1_198_overledenZonderDonor (g : Geboortesituatie) (o : OverledenPartner) (h : g.donorbevruchting = none) (w : o.wie = .vrouw) :
    o.gescheiden g = false ∧ ({ g with overledenPartner := some o, partner := some .man } : Geboortesituatie).tweedeOuder = some (.huidige .man) := by
  simp [OverledenPartner.gescheiden, Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, h, w]

/-- Alle gronden voor moederschap (art. 1:198 lid 1) en vaderschap (art. 1:199), naast de geboorte zelf. -/
@[artikel "1:198" 1, artikel "1:199"]
inductive Oudergrond where
  /-- Alleen voor de moeder: uit haar is het kind geboren. -/
  | baring
  | partnerVanMoeder
  | erkenning
  | gerechtelijkeVaststelling
  | adoptie
  deriving DecidableEq, Repr

/-- Hoe de grond in een `Stamboom` telt. -/
def Oudergrond.band : Oudergrond → Ouderschapsgrond
  | .baring | .partnerVanMoeder => .geboorte
  | .erkenning => .erkenning
  | .gerechtelijkeVaststelling => .gerechtelijkeVaststelling
  | .adoptie => .adoptie

/-- Elke grond van art. 1:198 en 1:199 geeft bloedverwantschap naar art. 1:3, ook als er geen biologische band is. -/
theorem art1_198_verwantschap (g : Oudergrond) : g.band.teltAlsGeboorte = true := by cases g <;> rfl

/-! ## Ontkenning (art. 1:200–1:202b) -/

/-- Wie het ouderschap van de partner kan ontkennen. -/
@[artikel "1:200" 1, artikel "1:202a" 1]
inductive Ontkenner where
  | geboortemoeder
  /-- De vader (art. 1:200) of de moeder van art. 1:198 lid 1 onder b (art. 1:202a). -/
  | partner
  | kind
  deriving DecidableEq, Repr

/-- Waarmee de partner heeft ingestemd. -/
@[artikel "1:200" 3, artikel "1:202a" 2]
inductive Verwekkingsinstemming where
  | geen
  /-- Art. 1:202a lid 2: "met de kunstmatige donorbevruchting, bedoeld in artikel 198". -/
  | donorbevruchting
  /-- Art. 1:200 lid 3: met een andere "daad die de verwekking van het kind tot gevolg kan hebben gehad". -/
  | andereDaad
  deriving DecidableEq, Repr

/-- De feiten bij een ontkenning. -/
@[artikel "1:200" 1, artikel "1:200" 2, artikel "1:200" 3, artikel "1:200" 4, artikel "1:202a" 1, artikel "1:202a" 2]
structure Ontkenningsfeiten where
  /-- Waardoor de betrokkene ouder is. Ontkennen kan alleen bij ouderschap door huwelijk of partnerschap (art. 1:198 lid 1 onder b en 1:199 onder a en b). -/
  grond : Oudergrond := .partnerVanMoeder
  biologischeOuder : Bool
  /-- De partner wist vóór het huwelijk of partnerschap van de zwangerschap. -/
  wistVoorHuwelijk : Bool := false
  instemming : Verwekkingsinstemming := .geen
  /-- De moeder bedroog de partner over de verwekker. -/
  bedrogen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:200 lid 1–4: ontkenning van het vaderschap. Het kind kan altijd; de ouders niet als de man het vooraf wist of instemde, behalve de bedrogen vader. -/
@[artikel "1:200" 1, artikel "1:200" 2, artikel "1:200" 3, artikel "1:200" 4]
def art1_200_kanOntkennen (w : Ontkenner) (f : Ontkenningsfeiten) : Bool :=
  f.grond == .partnerVanMoeder && !f.biologischeOuder && match w with
    | .kind => true
    | .geboortemoeder => !(f.wistVoorHuwelijk || f.instemming != .geen)
    | .partner => f.bedrogen || !(f.wistVoorHuwelijk || f.instemming != .geen)

/-- Art. 1:202a lid 1 en 2: ontkenning van het moederschap. Er is geen uitzondering voor bedrog, en alleen instemming met de donorbevruchting telt. -/
@[artikel "1:202a" 1, artikel "1:202a" 2]
def art1_202a_kanOntkennen (w : Ontkenner) (f : Ontkenningsfeiten) : Bool :=
  f.grond == .partnerVanMoeder && !f.biologischeOuder && (w == .kind || !(f.wistVoorHuwelijk || f.instemming == .donorbevruchting))

/-- **Bij dezelfde kennis en dezelfde donorbevruchting verschillen vader en duomoeder in één geval: bedrog.** De bedrogen vader mag ontkennen hoewel hij van de zwangerschap wist; de bedrogen moeder niet. -/
theorem art1_202a_verschil (w : Ontkenner) (f : Ontkenningsfeiten) (i : f.instemming ≠ .andereDaad) :
    art1_200_kanOntkennen w f ≠ art1_202a_kanOntkennen w f ↔ w = .partner ∧ f.grond = .partnerVanMoeder ∧ f.biologischeOuder = false ∧ f.bedrogen = true ∧
      (f.wistVoorHuwelijk = true ∨ f.instemming = .donorbevruchting) := by
  obtain ⟨g, a, b, c, d⟩ := f
  revert i
  cases w <;> cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Instemmen met een andere daad dan de donorbevruchting houdt een vader aan zijn vaderschap, een duomoeder niet aan haar moederschap** (1:200 lid 3 tegenover 1:202a lid 2). -/
theorem art1_202a_andereDaad :
    let f : Ontkenningsfeiten := { biologischeOuder := false, instemming := .andereDaad }
    art1_200_kanOntkennen .partner f = false ∧ art1_202a_kanOntkennen .partner f = true ∧ art1_200_kanOntkennen .kind f = true := by decide

/-- **Een erkenning kan niemand ontkennen**: daarvoor is de vernietiging van art. 1:205. -/
theorem art1_200_nietBijErkenning (w : Ontkenner) (f : Ontkenningsfeiten) (h : f.grond ≠ .partnerVanMoeder) :
    art1_200_kanOntkennen w f = false ∧ art1_202a_kanOntkennen w f = false := by simp [art1_200_kanOntkennen, art1_202a_kanOntkennen, h]

/-- Art. 1:200 lid 6 (en 1:205 lid 4): het kind heeft drie jaar nadat het bekend werd met het feit; werd het dat als minderjarige, dan drie jaar na zijn meerderjarigheid. -/
@[artikel "1:200" 6, artikel "1:205" 4]
def art1_200_lid6_kindTot (meerderjarigOp bekend : Dag) : Dag := Kalender.jarenLater (max meerderjarigOp bekend) 3

/-- Art. 1:200 lid 5 en 6: de laatste dag van het verzoek. De moeder heeft een jaar na de geboorte. De vader heeft een jaar nadat hij bekend werd met het feit dat hij vermoedelijk niet de biologische vader is
(`bekend`), het kind drie jaar; weten zij het nog niet, dan loopt er geen termijn. Gekozen lezing: wist de vader het al voor de geboorte, dan loopt zijn jaar vanaf de geboorte, want eerder is er geen vaderschap
om te ontkennen. Andere lezing: het loopt vanaf de dag dat hij het wist. -/
@[artikel "1:200" 5, artikel "1:200" 6]
def art1_200_uiterlijk (w : Ontkenner) (geboren meerderjarigOp : Dag) (bekend : Option Dag) : Option Dag := match w with
  | .geboortemoeder => some (Kalender.jarenLater geboren 1)
  | .partner => bekend.map fun b => Kalender.jarenLater (max geboren b) 1
  | .kind => bekend.map (art1_200_lid6_kindTot meerderjarigOp)

/-- Art. 1:202a lid 3 en 4: beide moeders een jaar na de geboorte, het kind drie jaar na zijn meerderjarigheid. Bekendheid telt niet. -/
@[artikel "1:202a" 3, artikel "1:202a" 4]
def art1_202a_uiterlijk (w : Ontkenner) (geboren meerderjarigOp : Dag) : Dag := match w with
  | .geboortemoeder | .partner => Kalender.jarenLater geboren 1
  | .kind => Kalender.jarenLater meerderjarigOp 3

/-- **Wie op zijn dertigste hoort dat zijn ouder niet zijn biologische ouder is, kan een vader nog drie jaar ontkennen, een duomoeder al negen jaar niet meer.**
Voor wie het als kind al wist, zijn de termijnen gelijk. -/
theorem art1_202a_kindtermijn :
    art1_200_uiterlijk .kind (Datum.nr ⟨1994, 2, 9⟩) (Datum.nr ⟨2012, 2, 9⟩) (some (Datum.nr ⟨2024, 2, 9⟩)) = some (Datum.nr ⟨2027, 2, 9⟩) ∧
      art1_202a_uiterlijk .kind (Datum.nr ⟨1994, 2, 9⟩) (Datum.nr ⟨2012, 2, 9⟩) = Datum.nr ⟨2015, 2, 9⟩ := by decide +kernel

theorem art1_202a_kindtermijn_gelijk (g m b : Nat) (h : b ≤ m) : art1_200_uiterlijk .kind g m (some b) = some (art1_202a_uiterlijk .kind g m) := by
  have : max m b = m := Nat.max_eq_left h
  simp only [art1_200_uiterlijk, art1_200_lid6_kindTot, art1_202a_uiterlijk, Option.map_some]
  exact congrArg (fun x => some (Kalender.jarenLater x 3)) this

/-- **De moeder verliest haar recht na een jaar, ook als zij het pas later ontdekt; de vader niet**, en zolang hij niets vermoedt loopt voor hem geen termijn. -/
theorem art1_200_moederEnVader :
    let g := Datum.nr ⟨2015, 1, 1⟩; let m := Datum.nr ⟨2033, 1, 1⟩
    (∀ b, art1_200_uiterlijk .geboortemoeder g m b = some (Datum.nr ⟨2016, 1, 1⟩)) ∧ art1_200_uiterlijk .partner g m (some (Datum.nr ⟨2024, 2, 9⟩)) = some (Datum.nr ⟨2025, 2, 9⟩) ∧
      art1_200_uiterlijk .partner g m none = none := ⟨fun _ => by simp only [art1_200_uiterlijk]; decide +kernel, by decide +kernel, rfl⟩

/-- Wist de vader het al tijdens de zwangerschap, dan heeft hij een jaar vanaf de geboorte. -/
theorem art1_200_wistVoorGeboorte (g m b : Dag) (h : b ≤ g) : art1_200_uiterlijk .partner g m (some b) = art1_200_uiterlijk .geboortemoeder g m none := by
  have : max g b = g := Nat.max_eq_left h
  simp only [art1_200_uiterlijk, Option.map_some]
  exact congrArg (fun x => some (Kalender.jarenLater x 1)) this

/-- Een beschikking die een ouderschap wegneemt of vaststelt. -/
@[artikel "1:202" 1, artikel "1:202b" 2, artikel "1:206" 1, artikel "1:207" 5]
inductive Afstammingsbeschikking where
  /-- De ontkenning van het vaderschap (art. 1:202) of van het moederschap (art. 1:202b lid 2, overeenkomstig). -/
  | ontkenning
  | vernietigingErkenning
  | vaststelling
  deriving DecidableEq, Repr

/-- Wat iemand heeft genoten doordat hij wel of geen kind of ouder was. -/
@[artikel "1:202" 3, artikel "1:206" 3, artikel "1:207" 5]
inductive Afstammingsvoordeel where
  /-- Kosten van verzorging en opvoeding, of van levensonderhoud en studie. -/
  | verzorgingOfStudie
  | vruchtgenot
  /-- Een ander vermogensrechtelijk voordeel; bij art. 1:206 een voordeel dat "uit de erkenning" is voortgevloeid. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:202 lid 3 (ook voor het moederschap, art. 1:202b lid 2), 1:206 lid 3 en 1:207 lid 5: het hoogste bedrag dat terug kan moeten. Kosten en vruchtgenot nooit, maar alleen art. 1:202 en 1:206 zeggen dat; art. 1:207
noemt ze niet, zodat zij daar tellen als elk ander voordeel. Een ander voordeel alleen "voor zover" de genieter er ten tijde van het verzoek nog door was gebaat (`gebaat`). -/
@[artikel "1:202" 3, artikel "1:202b" 2, artikel "1:206" 3, artikel "1:207" 5]
def Afstammingsbeschikking.hoogstensTerug (b : Afstammingsbeschikking) (v : Afstammingsvoordeel) (genoten gebaat : Nat) : Nat :=
  if b != .vaststelling && v != .ander then 0 else min genoten gebaat

/-- **Wie van € 10.000 bij het verzoek nog voor € 4.000 baat heeft, geeft hooguit € 4.000 terug.** Genoten vruchtgenot blijft na een ontkenning of vernietiging helemaal buiten schot; na een vaststelling beperkt de
wet de teruggave alleen tot wat er nog van is. -/
theorem art1_202_terug (b : Afstammingsbeschikking) (g n : Nat) :
    b.hoogstensTerug .ander 10000 4000 = 4000 ∧ b.hoogstensTerug .ander g n ≤ n ∧ (b.hoogstensTerug .vruchtgenot 10000 4000 = 0 ↔ b ≠ .vaststelling) ∧
      b.hoogstensTerug .verzorgingOfStudie g n = b.hoogstensTerug .vruchtgenot g n := by
  cases b <;> simp [Afstammingsbeschikking.hoogstensTerug] <;> omega

/-- Art. 1:202 lid 2 (ook voor het moederschap, art. 1:202b lid 2), 1:206 lid 2 en 1:207 lid 5: "Te goeder trouw door derden verkregen rechten worden hierdoor nochtans niet geschaad." -/
@[artikel "1:202" 2, artikel "1:202b" 2, artikel "1:206" 2, artikel "1:207" 5]
def art1_202_lid2_geschaad (doorDerde teGoederTrouw : Bool) : Bool := !(doorDerde && teGoederTrouw)

/-- Alleen de combinatie beschermt: een derde die beter wist niet, en het kind of de ouder zelf ook niet. -/
theorem art1_202_lid2_derde (d t : Bool) : art1_202_lid2_geschaad d t = false ↔ d = true ∧ t = true := by cases d <;> cases t <;> decide

/-- Wat een ouderschap doet beginnen of wegvallen. -/
@[artikel "1:198" 1, artikel "1:202" 1, artikel "1:203" 2, artikel "1:206" 1, artikel "1:207" 5]
inductive Afstammingsfeit where
  /-- De verklaring van art. 1:198 lid 1 onder b, overgelegd bij de geboorteaangifte. -/
  | donorverklaring
  | erkenning
  | beschikking (b : Afstammingsbeschikking) (inKrachtVanGewijsde : Bool)
  deriving DecidableEq, Repr

/-- Vanaf welke dag het feit werkt. De erkenning werkt "vanaf het tijdstip waarop zij is gedaan" (`erkend`; art. 1:203 lid 2), de donorverklaring "terug tot aan de geboorte" (art. 1:198 lid 1 onder b). Een beschikking werkt
pas als zij in kracht van gewijsde is gegaan (anders `none`), en dan terug: ontkenning en vaststelling tot de geboorte, vernietiging tot de erkenning ("geacht nimmer gevolg te hebben gehad"). -/
@[artikel "1:198" 1, artikel "1:202" 1, artikel "1:202b" 2, artikel "1:203" 2, artikel "1:206" 1, artikel "1:207" 5]
def Afstammingsfeit.werktVanaf (a : Afstammingsfeit) (geboren erkend : Dag) : Option Dag := match a with
  | .donorverklaring => some geboren
  | .erkenning => some erkend
  | .beschikking b gewijsde => if gewijsde then some (if b == .vernietigingErkenning then erkend else geboren) else none

/-- **Wie erkend wordt, is pas vanaf de erkenning kind van zijn vader; wie een vaststelling vraagt, vanaf de geboorte.** -/
theorem art1_207_beterDanErkenning (g e : Nat) (h : g < e) :
    ∃ x y, (Afstammingsfeit.beschikking .vaststelling true).werktVanaf g e = some x ∧ Afstammingsfeit.erkenning.werktVanaf g e = some y ∧ x < y := ⟨g, e, rfl, rfl, h⟩

/-- **Zolang er hoger beroep openstaat, doet de beschikking nog niets**; daarna werkt een vernietiging terug tot de erkenning, zodat die nooit gevolg had, en een ontkenning tot de geboorte. -/
theorem art1_202_gewijsde (b : Afstammingsbeschikking) (g e : Dag) : (Afstammingsfeit.beschikking b false).werktVanaf g e = none ∧
    (Afstammingsfeit.beschikking .vernietigingErkenning true).werktVanaf g e = Afstammingsfeit.erkenning.werktVanaf g e ∧ (Afstammingsfeit.beschikking .ontkenning true).werktVanaf g e = some g := ⟨rfl, rfl, rfl⟩

/-- Vanaf welke dag de tweede ouder door geboorte dat is: een man vanaf de geboorte, een vrouw door de verklaring die bij de aangifte ligt, met terugwerkende kracht. -/
@[artikel "1:198" 1, artikel "1:199"]
def Geboortesituatie.tweedeOuderVanaf (g : Geboortesituatie) (aangifte : Dag) : Option Dag := g.tweedeOuder.bind fun o => match o.wie with
  | .man => some g.geboren
  | .vrouw => Afstammingsfeit.donorverklaring.werktVanaf g.geboren aangifte

/-- **De duomoeder is moeder vanaf de geboorte, niet pas vanaf de aangifte**: wie door de geboorte tweede ouder is, is dat altijd vanaf die dag. -/
theorem art1_198_terugwerkend (g : Geboortesituatie) (a : Dag) (h : g.tweedeOuder.isSome = true) : g.tweedeOuderVanaf a = some g.geboren := by
  obtain ⟨o, h⟩ := Option.isSome_iff_exists.1 h
  simp only [Geboortesituatie.tweedeOuderVanaf, h, Option.bind_some]
  cases o.wie <;> rfl

/-! ## Erkenning (art. 1:203–1:206) -/

/-- Mogen twee mensen "krachtens artikel 41" niet met elkaar trouwen? Dat geldt voor elke verwantschap die zij hebben; een ontheffing van de minister (art. 1:41 lid 2) helpt alleen broers en zussen door adoptie. -/
@[artikel "1:204" 1, artikel "1:207" 2, artikel "1:227" 1]
def huwelijkVerboden (verwantschappen : List Huwelijksverwantschap) (ontheffing : Bool) : Bool := verwantschappen.any fun b => art1_41_verboden b.weg b.doorAdoptie ontheffing

/-- Wie toestemming voor een erkenning geeft. -/
@[artikel "1:204" 1, artikel "1:204" 3, artikel "1:204" 4]
inductive Toestemmende where
  | moeder
  | vader
  | kind
  deriving DecidableEq, Repr

/-- Wie een vervangende toestemming vraagt. -/
@[artikel "1:204" 3, artikel "1:204" 4]
inductive VerzoekerErkenning where
  | verwekker
  /-- Biologische vader, niet de verwekker (donor), met of zonder nauwe persoonlijke betrekking. -/
  | biologischeVader (nauweBetrekking : Bool)
  /-- Levensgezel van de moeder die met de verwekking instemde. -/
  | instemmendeLevensgezel
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:204 lid 3 en 4: de rechtbank kan de toestemming vervangen. Voor de verwekker en de betrokken donor tenzij het de moeder of het kind schaadt; voor de levensgezel alleen als het in het belang van het kind is. Beide leden
noemen alleen "de toestemming van de moeder wier kind de leeftijd van zestien jaren nog niet heeft bereikt, dan wel de toestemming van het kind van twaalf jaren of ouder", dus niet die van de vader (`van`). -/
@[artikel "1:204" 3, artikel "1:204" 4]
def art1_204_vervangbaar (v : VerzoekerErkenning) (van : Toestemmende) (leeftijdKind : Nat) (schaadtMoederOfKind inBelangKind : Bool) : Bool :=
  (match van with
    | .moeder => decide (leeftijdKind < 16)
    | .vader => false
    | .kind => decide (12 ≤ leeftijdKind)) &&
  match v with
    | .verwekker | .biologischeVader true => !schaadtMoederOfKind
    | .instemmendeLevensgezel => inBelangKind
    | .biologischeVader false | .ander => false

/-- **De bewijslast ligt anders.** Is er schade noch een aangetoond belang, dan krijgt de verwekker toestemming en de duomoeder niet. -/
theorem art1_204_bewijslast : art1_204_vervangbaar .verwekker .moeder 5 false false = true ∧ art1_204_vervangbaar .instemmendeLevensgezel .moeder 5 false false = false ∧
    art1_204_vervangbaar .verwekker .moeder 5 true true = false ∧ art1_204_vervangbaar .instemmendeLevensgezel .moeder 5 true true = true := by decide

/-- **De rechtbank vervangt de toestemming van de moeder tot het kind zestien is en die van het kind vanaf twaalf.** Een ander dan de verwekker, de betrokken donor of de instemmende levensgezel krijgt haar nooit, ook niet als
de erkenning goed is voor het kind. -/
theorem art1_204_vervangbaar_leeftijd (k : Nat) (van : Toestemmende) (s b : Bool) :
    (art1_204_vervangbaar .verwekker .moeder k false b = true ↔ k < 16) ∧ (art1_204_vervangbaar .instemmendeLevensgezel .kind k s true = true ↔ 12 ≤ k) ∧
      art1_204_vervangbaar .ander van k s b = false ∧ art1_204_vervangbaar (.biologischeVader false) van k s b = false := by
  simp [art1_204_vervangbaar]

/-- Hoe iemand met de erkenning instemt. -/
@[artikel "1:204" 1, artikel "1:204" 2, artikel "1:204" 3, artikel "1:204" 4]
inductive Toestemmingswijze where
  | geen
  | mondeling
  /-- Lid 1 onder c en d: "voorafgaande schriftelijke toestemming". -/
  | schriftelijkVooraf
  | schriftelijkAchteraf
  /-- Lid 2: "ter gelegenheid van het opmaken van de akte van erkenning". -/
  | bijAkte
  /-- Lid 3 en 4: de rechtbank gaf vervangende toestemming op verzoek van `door`. -/
  | vervangen (door : VerzoekerErkenning) (schaadtMoederOfKind inBelangKind : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:204 lid 1 onder c en d en lid 2 tot en met 4: volstaat dit als toestemming van `van`? -/
@[artikel "1:204" 1, artikel "1:204" 2, artikel "1:204" 3, artikel "1:204" 4]
def Toestemmingswijze.volstaat (t : Toestemmingswijze) (van : Toestemmende) (leeftijdKind : Nat) : Bool := match t with
  | .geen | .mondeling | .schriftelijkAchteraf => false
  | .schriftelijkVooraf | .bijAkte => true
  | .vervangen door schaadt belang => art1_204_vervangbaar door van leeftijdKind schaadt belang

/-- Staat iemand die erkent of toestemt onder curatele? -/
@[artikel "1:204" 5]
structure Erkenningscuratele where
  /-- Onder curatele "wegens zijn lichamelijke of geestelijke toestand", dus niet wegens gewoonte van drank- of drugsmisbruik. -/
  wegensToestand : Bool := false
  /-- De kantonrechter gaf vooraf toestemming. -/
  kantonrechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:204 lid 5: hij "mag slechts erkennen of toestemming verlenen voor erkenning nadat daartoe toestemming is verkregen van de kantonrechter". -/
@[artikel "1:204" 5]
def Erkenningscuratele.mag (c : Erkenningscuratele) : Bool := !c.wegensToestand || c.kantonrechter

/-- De toestemming van een ouder of het kind. -/
@[artikel "1:204" 1, artikel "1:204" 5]
structure Erkenningstoestemming where
  wijze : Toestemmingswijze := .geen
  curatele : Erkenningscuratele := {}
  deriving DecidableEq, Repr

/-- Lid 5 is voor deze toestemming nageleefd. Een toestemming van de rechtbank geeft niemand onder curatele. -/
@[artikel "1:204" 5]
def Erkenningstoestemming.mag (t : Erkenningstoestemming) : Bool := t.curatele.mag || match t.wijze with
  | .vervangen .. => true
  | _ => false

/-- Een erkenning. Leeftijden in hele jaren op de dag van de erkenning; een ongeboren kind heeft leeftijd 0. -/
@[artikel "1:203" 1, artikel "1:204" 1, artikel "1:204" 5]
structure Erkenning where
  /-- Akte van erkenning van een ambtenaar van de burgerlijke stand, of een notariële akte. -/
  bijAkte : Bool := true
  leeftijdErkenner : Nat
  leeftijdKind : Nat
  /-- Alle verwantschappen tussen de erkenner en de moeder. -/
  verwantAanMoeder : List Huwelijksverwantschap := []
  /-- Ontheffing van de minister van het verbod van art. 1:41 (lid 2 van dat artikel). -/
  ontheffing : Bool := false
  /-- De ene ouder die het kind al heeft: "de moeder of de vader". -/
  ouder : Toestemmende := .moeder
  toestemmingOuder : Erkenningstoestemming
  toestemmingKind : Erkenningstoestemming := {}
  aantalOuders : Nat := 1
  curatele : Erkenningscuratele := {}
  deriving DecidableEq, Repr

/-- Art. 1:204 lid 1: de nietigheidsgronden, onder a tot en met e. -/
@[artikel "1:204" 1]
inductive Erkenningsgebrek where
  | huwelijksbeletsel
  | jongerDanZestien
  | geenToestemmingOuder
  | geenToestemmingKind
  | tweeOuders
  deriving DecidableEq, Repr

/-- De nietigheidsgronden die zich voordoen. Of een toestemming volstaat, zeggen lid 2 tot en met 4 (`Toestemmingswijze.volstaat`). -/
@[artikel "1:204" 1, artikel "1:204" 2, artikel "1:204" 3, artikel "1:204" 4]
def Erkenning.gebreken (e : Erkenning) : List Erkenningsgebrek :=
  (if huwelijkVerboden e.verwantAanMoeder e.ontheffing then [.huwelijksbeletsel] else []) ++
  (if e.leeftijdErkenner < 16 then [.jongerDanZestien] else []) ++
  (if e.leeftijdKind < 16 && !e.toestemmingOuder.wijze.volstaat e.ouder e.leeftijdKind then [.geenToestemmingOuder] else []) ++
  (if 12 ≤ e.leeftijdKind && !e.toestemmingKind.wijze.volstaat .kind e.leeftijdKind then [.geenToestemmingKind] else []) ++
  (if 2 ≤ e.aantalOuders then [.tweeOuders] else [])

/-- Art. 1:203 lid 1 en 1:204 lid 1: een geldige erkenning. -/
@[artikel "1:203" 1, artikel "1:204" 1]
def Erkenning.geldig (e : Erkenning) : Bool := e.bijAkte && e.gebreken.isEmpty

/-- Is aan art. 1:204 voldaan, ook aan lid 5 (`Erkenningscuratele.mag`)? Dat lid geldt voor de erkenner en voor ieder wiens toestemming nodig is. -/
@[artikel "1:204" 5]
def Erkenning.magErkennen (e : Erkenning) : Bool :=
  e.geldig && e.curatele.mag && (decide (16 ≤ e.leeftijdKind) || e.toestemmingOuder.mag) && (decide (e.leeftijdKind < 12) || e.toestemmingKind.mag)

/-- **De kantonrechter staat niet bij de nietigheidsgronden.** Wie onder curatele staat en zonder diens toestemming erkent of toestemt, doet dat in strijd met lid 5, maar lid 1 maakt de
erkenning niet nietig. -/
theorem art1_204_lid5_nietNietig :
    let c : Erkenningscuratele := { wegensToestand := true }
    let e : Erkenning := { leeftijdErkenner := 40, leeftijdKind := 1, toestemmingOuder := { wijze := .schriftelijkVooraf } }
    e.magErkennen = true ∧ ({ e with curatele := c }.geldig = true ∧ { e with curatele := c }.magErkennen = false) ∧
      ({ e with toestemmingOuder := ⟨.schriftelijkVooraf, c⟩ }.geldig = true ∧ { e with toestemmingOuder := ⟨.schriftelijkVooraf, c⟩ }.magErkennen = false) ∧
      { e with toestemmingOuder := ⟨.schriftelijkVooraf, { c with kantonrechter := true }⟩ }.magErkennen = true ∧
      { e with leeftijdKind := 16, toestemmingOuder := ⟨.geen, c⟩, toestemmingKind := ⟨.bijAkte, c⟩ }.magErkennen = false := by decide

/-- **De curatele van een ouder telt tot het kind zestien is, die van het kind vanaf twaalf**: alleen dan is hun toestemming nodig. Vervangt de rechtbank de toestemming van een moeder onder curatele, dan hoeft de kantonrechter
er niet meer aan te pas te komen. -/
theorem art1_204_lid5_leeftijd (k : Nat) :
    let onder (w : Toestemmingswijze) : Erkenningstoestemming := { wijze := w, curatele := { wegensToestand := true } }
    let ja : Erkenningstoestemming := { wijze := .schriftelijkVooraf }
    let e (o c : Erkenningstoestemming) : Erkenning := { leeftijdErkenner := 40, leeftijdKind := k, toestemmingOuder := o, toestemmingKind := c }
    ((e (onder .schriftelijkVooraf) ja).magErkennen = true ↔ 16 ≤ k) ∧ ((e ja (onder .schriftelijkVooraf)).magErkennen = true ↔ k < 12) ∧
      (k < 16 → (e (onder (.vervangen .verwekker false false)) ja).magErkennen = true) := by
  refine ⟨?_, ?_, fun h => ?_⟩ <;>
    simp_all [Erkenning.magErkennen, Erkenning.geldig, Erkenning.gebreken, huwelijkVerboden, Toestemmingswijze.volstaat, art1_204_vervangbaar, Erkenningstoestemming.mag, Erkenningscuratele.mag]

/-- **Vanaf zestien jaar kan iemand erkennen, en alleen zolang het kind geen twee ouders heeft.** -/
theorem art1_204_erkennerEnOuders (l n : Nat) :
    ({ leeftijdErkenner := l, leeftijdKind := 1, toestemmingOuder := { wijze := .bijAkte }, aantalOuders := n } : Erkenning).geldig = true ↔ 16 ≤ l ∧ n < 2 := by
  simp [Erkenning.geldig, Erkenning.gebreken, huwelijkVerboden, Toestemmingswijze.volstaat]

/-- **Van twaalf tot en met vijftien jaar is dubbele toestemming nodig, vanaf zestien telt alleen het kind.** -/
theorem art1_204_leeftijden :
    let ja : Erkenningstoestemming := { wijze := .schriftelijkVooraf }
    let e (k : Nat) (o c : Erkenningstoestemming) : Erkenning := { leeftijdErkenner := 40, leeftijdKind := k, toestemmingOuder := o, toestemmingKind := c }
    (e 11 ja {}).geldig = true ∧ (e 12 ja {}).geldig = false ∧ (e 15 {} ja).geldig = false ∧ (e 16 {} ja).geldig = true := by decide

/-- **Een mondelinge toestemming vooraf of een brief achteraf redt de erkenning niet**, een toestemming bij het opmaken van de akte wel. -/
theorem art1_204_vorm (t : Toestemmingswijze) (h : ∀ d s b, t ≠ .vervangen d s b) :
    ({ leeftijdErkenner := 40, leeftijdKind := 5, toestemmingOuder := { wijze := t } } : Erkenning).geldig = true ↔ t = .schriftelijkVooraf ∨ t = .bijAkte := by
  cases t <;> first | decide | exact absurd rfl (h _ _ _)

/-- **Weigert de moeder, dan kan de verwekker naar de rechtbank; weigert de vader als enige ouder, dan niet.** Lid 1 onder c eist toestemming "van de moeder of de vader", maar lid 3 en 4 vervangen alleen die van de moeder en
het kind. -/
theorem art1_204_vaderWeigert (d : VerzoekerErkenning) (s b : Bool) :
    let e (o : Toestemmende) (w : Toestemmingswijze) : Erkenning := { leeftijdErkenner := 40, leeftijdKind := 5, ouder := o, toestemmingOuder := { wijze := w } }
    (e .moeder (.vervangen .verwekker false b)).geldig = true ∧ (e .vader (.vervangen d s b)).gebreken = [.geenToestemmingOuder] ∧ (e .vader .bijAkte).geldig = true := by
  refine ⟨by cases b <;> decide, ?_, by decide⟩
  simp [Erkenning.gebreken, huwelijkVerboden, Toestemmingswijze.volstaat, art1_204_vervangbaar]

/-- **Een oom kan het kind van zijn nicht erkennen, een broer dat van zijn zus niet.** Art. 1:204 verwijst naar het vaste verbod van art. 1:41, niet naar art. 1:41a. -/
theorem art1_204_verwant (v : Huwelijksverwantschap) (o : Bool) :
    (({ leeftijdErkenner := 40, leeftijdKind := 1, toestemmingOuder := { wijze := .bijAkte }, verwantAanMoeder := [v], ontheffing := o } : Erkenning).geldig = !art1_41_verboden v.weg v.doorAdoptie o) ∧
      art1_41_verboden ⟨1, 1⟩ false false = true ∧ art1_41_verboden ⟨1, 2⟩ false false = false := by
  refine ⟨?_, by decide, by decide⟩
  cases h : art1_41_verboden v.weg v.doorAdoptie o <;> simp [Erkenning.geldig, Erkenning.gebreken, huwelijkVerboden, Toestemmingswijze.volstaat, h]

/-- Waardoor iemand tot een erkenning of toestemming is gebracht. -/
@[artikel "1:205" 1, artikel "1:205a" 1]
inductive Wilsgebrek where
  | bedreiging
  | dwaling
  | bedrog
  | misbruikVanOmstandigheden
  deriving DecidableEq, Repr

/-- Wie vernietiging vraagt. -/
@[artikel "1:205" 1, artikel "1:205" 2, artikel "1:205a" 1, artikel "1:205a" 2]
inductive VerzoekerVernietiging where
  | kind (erkendAlsMeerderjarige : Bool)
  /-- De erkenner of de moeder die toestemde. -/
  | ouder (gebrek : Option Wilsgebrek) (tijdensMinderjarigheid : Bool)
  | openbaarMinisterie (strijdOpenbareOrde : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:205 lid 1 en 2 en 1:205a: vernietiging, alleen als de erkenner niet de biologische ouder is. Misbruik van omstandigheden telt alleen tijdens de minderjarigheid. -/
@[artikel "1:205" 1, artikel "1:205" 2, artikel "1:205a" 1, artikel "1:205a" 2]
def VerzoekerVernietiging.kanVerzoeken (v : VerzoekerVernietiging) (biologischeOuder : Bool) : Bool := !biologischeOuder && match v with
  | .kind erkendAlsMeerderjarige => !erkendAlsMeerderjarige
  | .ouder gebrek minderjarig => gebrek.any fun g => g != .misbruikVanOmstandigheden || minderjarig
  | .openbaarMinisterie strijd => strijd

/-- **Een gedwongen biologische vader zit vast aan zijn erkenning**: elke weg vraagt dat de erkenner niet de biologische ouder is. -/
theorem art1_205_biologisch (v : VerzoekerVernietiging) : v.kanVerzoeken true = false := rfl

/-- **Wie weet dat het kind niet van hem is, kan niet op zijn erkenning terugkomen**: zonder wilsgebrek geen vernietiging, terwijl het kind dat wel kan. -/
theorem art1_205_spijt (m : Bool) : (VerzoekerVernietiging.ouder none m).kanVerzoeken false = false ∧ (VerzoekerVernietiging.kind false).kanVerzoeken false = true := ⟨rfl, rfl⟩

/-- De dagen waar de termijnen van art. 1:200, 1:202a en 1:205 vanaf lopen. -/
@[artikel "1:200" 5, artikel "1:200" 6, artikel "1:202a" 3, artikel "1:202a" 4, artikel "1:205" 3, artikel "1:205" 4]
structure Termijnfeiten where
  geboren : Dag
  meerderjarigOp : Dag
  /-- De verzoeker werd bekend met het feit dat de ouder vermoedelijk niet de biologische ouder is; `none`: nog niet. -/
  bekend : Option Dag := none
  /-- De bedreiging of het misbruik van omstandigheden hield op te werken; `none`: nog niet. -/
  invloedOpgehouden : Option Dag := none
  /-- Het bedrog of de dwaling is ontdekt; `none`: nog niet. -/
  gebrekOntdekt : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:205 lid 3 en 4: de laatste dag; `none`: er loopt geen termijn. Voor een ouder bij bedreiging en misbruik van omstandigheden een jaar "nadat deze invloed heeft opgehouden te werken", bij bedrog en dwaling een jaar
nadat hij die "heeft ontdekt"; voor het kind als in art. 1:200 lid 6; voor het openbaar ministerie nooit. -/
@[artikel "1:205" 3, artikel "1:205" 4, artikel "1:205a" 2]
def VerzoekerVernietiging.uiterlijk (v : VerzoekerVernietiging) (f : Termijnfeiten) : Option Dag := match v with
  | .kind _ => f.bekend.map (art1_200_lid6_kindTot f.meerderjarigOp)
  | .ouder (some .bedreiging) _ | .ouder (some .misbruikVanOmstandigheden) _ => f.invloedOpgehouden.map (Kalender.jarenLater · 1)
  | .ouder (some .bedrog) _ | .ouder (some .dwaling) _ => f.gebrekOntdekt.map (Kalender.jarenLater · 1)
  | .ouder none _ | .openbaarMinisterie _ => none

/-- **Wie onder bedreiging erkende, heeft een jaar vanaf het einde van de dreiging; wie bedrogen werd, een jaar vanaf de ontdekking.** De andere dag telt niet. -/
theorem art1_205_termijn (f : Termijnfeiten) (m : Bool) (d : Dag) :
    (VerzoekerVernietiging.ouder (some .bedreiging) m).uiterlijk { f with invloedOpgehouden := some d } = some (Kalender.jarenLater d 1) ∧
      (VerzoekerVernietiging.ouder (some .misbruikVanOmstandigheden) m).uiterlijk { f with invloedOpgehouden := none } = none ∧
      (VerzoekerVernietiging.ouder (some .bedrog) m).uiterlijk { f with gebrekOntdekt := some d } = some (Kalender.jarenLater d 1) ∧
      (VerzoekerVernietiging.ouder (some .dwaling) m).uiterlijk { f with gebrekOntdekt := none } = none := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Grond en termijn samen, ook na een overlijden (art. 1:201, 1:202b en 1:205 lid 5) -/

/-- Welk verzoek, en door wie. -/
@[artikel "1:200" 1, artikel "1:202a" 1, artikel "1:205" 1, artikel "1:205a" 1]
inductive Aantastingssoort where
  | ontkenningVaderschap (door : Ontkenner)
  | ontkenningMoederschap (door : Ontkenner)
  | vernietigingErkenning (door : VerzoekerVernietiging)
  deriving DecidableEq, Repr

/-- Een verzoek dat een bestaand ouderschap aantast. -/
@[artikel "1:200" 1, artikel "1:202a" 1, artikel "1:205" 1, artikel "1:205a" 1]
structure Aantasting where
  soort : Aantastingssoort
  feiten : Ontkenningsfeiten
  termijn : Termijnfeiten
  deriving DecidableEq, Repr

/-- Heeft de verzoeker een grond? Vernietigen kan alleen een erkenning, ontkennen alleen het ouderschap door huwelijk of partnerschap. -/
@[artikel "1:200" 1, artikel "1:202a" 1, artikel "1:205" 1, artikel "1:205" 2, artikel "1:205a" 1]
def Aantasting.grond (a : Aantasting) : Bool := match a.soort with
  | .ontkenningVaderschap w => art1_200_kanOntkennen w a.feiten
  | .ontkenningMoederschap w => art1_202a_kanOntkennen w a.feiten
  | .vernietigingErkenning v => a.feiten.grond == .erkenning && v.kanVerzoeken a.feiten.biologischeOuder

/-- De laatste dag voor de verzoeker zelf; `none`: er loopt (nog) geen termijn. -/
@[artikel "1:200" 5, artikel "1:200" 6, artikel "1:202a" 3, artikel "1:202a" 4, artikel "1:205" 3, artikel "1:205" 4]
def Aantasting.uiterlijk (a : Aantasting) : Option Dag := match a.soort with
  | .ontkenningVaderschap w => art1_200_uiterlijk w a.termijn.geboren a.termijn.meerderjarigOp a.termijn.bekend
  | .ontkenningMoederschap w => some (art1_202a_uiterlijk w a.termijn.geboren a.termijn.meerderjarigOp)
  | .vernietigingErkenning v => v.uiterlijk a.termijn

/-- Loopt de termijn op deze dag nog (of is zij nog niet begonnen)? -/
@[artikel "1:200" 5, artikel "1:200" 6, artikel "1:202a" 3, artikel "1:202a" 4, artikel "1:205" 3, artikel "1:205" 4]
def Aantasting.opTijd (a : Aantasting) (op : Dag) : Bool := a.uiterlijk.all fun d => decide (op ≤ d)

/-- Is er al een ouderschap om aan te tasten? Ontkennen kan pas vanaf de geboorte: de moeder verzoekt "binnen een jaar na de geboorte van het kind", en eerder is er geen vader of moeder door huwelijk of partnerschap. Een ongeboren kind kan wel zijn erkend. -/
@[artikel "1:200" 5, artikel "1:200" 6, artikel "1:202a" 3, artikel "1:202a" 4]
def Aantasting.begonnen (a : Aantasting) (op : Dag) : Bool := match a.soort with
  | .ontkenningVaderschap _ | .ontkenningMoederschap _ => decide (a.termijn.geboren ≤ op)
  | .vernietigingErkenning _ => true

/-- Het verzoek kan op deze dag worden gedaan: er is een grond, het ouderschap bestaat al en de termijn is niet voorbij. -/
@[artikel "1:200" 1, artikel "1:200" 5, artikel "1:200" 6, artikel "1:202a" 1, artikel "1:202a" 3, artikel "1:202a" 4, artikel "1:205" 1, artikel "1:205" 3, artikel "1:205" 4]
def Aantasting.kan (a : Aantasting) (op : Dag) : Bool := a.grond && a.begonnen op && a.opTijd op

/-- **Een vader die niets vermoedt, kan zijn vaderschap ook na twintig jaar nog ontkennen; zodra hij het vermoedt, heeft hij een jaar.** De moeder kan het dan al lang niet meer. -/
theorem art1_200_grondEnTermijn :
    let a (w : Ontkenner) (b : Option Dag) : Aantasting :=
      { soort := .ontkenningVaderschap w, feiten := { biologischeOuder := false }, termijn := { geboren := Datum.nr ⟨2004, 1, 1⟩, meerderjarigOp := Datum.nr ⟨2022, 1, 1⟩, bekend := b } }
    let nu := Datum.nr ⟨2024, 2, 9⟩
    (a .partner none).kan nu = true ∧ (a .partner (some (Datum.nr ⟨2023, 2, 9⟩))).kan nu = true ∧ (a .partner (some (Datum.nr ⟨2023, 2, 8⟩))).kan nu = false ∧
      (a .geboortemoeder none).kan nu = false ∧ { a .partner none with feiten := { biologischeOuder := true } }.kan nu = false := by decide +kernel

/-- **Tijdens de zwangerschap kan niemand het vaderschap of moederschap ontkennen**, een erkenning van het ongeboren kind kan dan wel al worden vernietigd. Vanaf de geboorte kunnen de ouders ontkennen. -/
theorem art1_200_nietVoorGeboorte (w : Ontkenner) (f : Ontkenningsfeiten) (t : Termijnfeiten) (op : Dag) (h : op < t.geboren) :
    (⟨.ontkenningVaderschap w, f, t⟩ : Aantasting).kan op = false ∧ (⟨.ontkenningMoederschap w, f, t⟩ : Aantasting).kan op = false ∧
      (let g := Datum.nr ⟨2024, 1, 1⟩; let t : Termijnfeiten := { geboren := g, meerderjarigOp := Datum.nr ⟨2042, 1, 1⟩, bekend := some (g - 90) }
       [Ontkenner.geboortemoeder, .partner].map (fun w => (⟨.ontkenningVaderschap w, { biologischeOuder := false }, t⟩ : Aantasting).kan g) = [true, true] ∧
         (⟨.vernietigingErkenning (.ouder (some .dwaling) false), { grond := .erkenning, biologischeOuder := false }, t⟩ : Aantasting).kan (g - 90) = true) := by
  refine ⟨by simp [Aantasting.kan, Aantasting.begonnen, Nat.not_le.2 h], by simp [Aantasting.kan, Aantasting.begonnen, Nat.not_le.2 h], by decide +kernel⟩

/-- Wie na het overlijden kan verzoeken. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5, artikel "1:205a" 2]
inductive Nabestaande where
  /-- Een afstammeling in de eerste graad van de overledene. -/
  | kindVanOverledene
  | ouderVanOverledene
  deriving DecidableEq, Repr

/-- In welke hoedanigheid de overledene het verzoek had kunnen doen. -/
inductive Aantastersrol where
  | ouder
  | kind
  | openbaarMinisterie
  deriving DecidableEq, Repr

def Ontkenner.rol : Ontkenner → Aantastersrol
  | .geboortemoeder | .partner => .ouder
  | .kind => .kind

def Aantastingssoort.rol : Aantastingssoort → Aantastersrol
  | .ontkenningVaderschap w | .ontkenningMoederschap w => w.rol
  | .vernietigingErkenning (.kind _) => .kind
  | .vernietigingErkenning (.ouder _ _) => .ouder
  | .vernietigingErkenning (.openbaarMinisterie _) => .openbaarMinisterie

/-- Art. 1:201 lid 1 en 1:202b lid 1: na de dood van een ouder verzoekt een kind van die ouder of, "bij gebreke van zodanige afstammeling", een ouder van die ouder. Art. 1:201 lid 2: na de dood van het kind alleen een afstammeling
van het kind. Art. 1:202b lid 2, 1:205 lid 5 en 1:205a lid 2 verklaren dit van overeenkomstige toepassing. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5, artikel "1:205a" 2]
def Nabestaande.treedtOp (n : Nabestaande) (rol : Aantastersrol) (overledeneHadKinderen : Bool) : Bool := match rol, n with
  | .ouder, .kindVanOverledene | .kind, .kindVanOverledene => overledeneHadKinderen
  | .ouder, .ouderVanOverledene => !overledeneHadKinderen
  | .kind, .ouderVanOverledene | .openbaarMinisterie, _ => false

/-- Art. 1:201 lid 1 en 2: de laatste dag voor de nabestaande. In het algemeen een jaar na het overlijden of de kennisneming daarvan. Overleed het kind minderjarig, dan een jaar nadat het
zelf het verzoek had kunnen doen. Dat is hier gelezen als de dag van zijn meerderjarigheid; een andere lezing let op de bijzondere curator (art. 1:212), die
het verzoek al eerder kan doen. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5, artikel "1:205a" 2]
def Aantasting.nabestaandeUiterlijk (a : Aantasting) (overleden bekend : Dag) : Dag :=
  Kalender.jarenLater (max bekend (if a.soort.rol == .kind then max overleden a.termijn.meerderjarigOp else overleden)) 1

/-- Art. 1:201, 1:202b en 1:205 lid 5: kan een nabestaande het verzoek op deze dag doen? Alleen als de overledene stierf "voor de afloop" van zijn eigen termijn (`Aantasting.uiterlijk`: voor elk verzoek een andere), op zijn vroegst op de dag van het overlijden en na de geboorte, en binnen een
jaar. Een vader die tijdens de zwangerschap overleed (art. 1:199 onder b), had de termijn nog voor zich. `bekend`: de dag waarop de nabestaande van het overlijden hoorde. Gekozen lezing: de nabestaande heeft niet meer recht dan de overledene; wie zelf geen grond had (art. 1:200 lid 2 en 3), laat er ook geen na. Andere lezing:
die beperking geldt alleen voor "de vader of moeder" zelf. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5, artikel "1:205a" 2]
def Aantasting.nabestaandeKan (a : Aantasting) (n : Nabestaande) (overledeneHadKinderen : Bool) (overleden bekend op : Dag) : Bool :=
  a.grond && a.opTijd overleden && n.treedtOp a.soort.rol overledeneHadKinderen && decide (overleden ≤ op) && a.begonnen op && decide (op ≤ a.nabestaandeUiterlijk overleden bekend)

/-- **Overlijdt een kind zonder zelf kinderen te hebben, dan vervalt de ontkenning namens het kind.** Lid 2 noemt alleen zijn afstammelingen, terwijl lid 1 ook de ouders van een
overleden echtgenoot laat verzoeken. De regel voor een minderjarig overleden kind betreft dus alleen wie zelf al jong ouder was. -/
theorem art1_201_kindZonderKinderen (a : Aantasting) (h : a.soort.rol = .kind) (n : Nabestaande) (o b op : Dag) : a.nabestaandeKan n false o b op = false := by
  cases n <;> simp [Aantasting.nabestaandeKan, Nabestaande.treedtOp, h]

/-- **Overlijdt een duomoeder twee jaar na de geboorte, een maand nadat zij hoorde dat zij niet de biologische moeder is, dan kan haar kind haar moederschap niet meer ontkennen; bij een vader kan dat nog wel.** Haar termijn is
een jaar na de geboorte (art. 1:202a lid 3), de zijne een jaar na de ontdekking (art. 1:200 lid 5). -/
theorem art1_202b_termijn :
    let a (s : Aantastingssoort) : Aantasting :=
      { soort := s, feiten := { biologischeOuder := false }, termijn := { geboren := Datum.nr ⟨2022, 1, 1⟩, meerderjarigOp := Datum.nr ⟨2040, 1, 1⟩, bekend := some (Datum.nr ⟨2023, 12, 1⟩) } }
    let dood := Datum.nr ⟨2024, 1, 1⟩; let nu := Datum.nr ⟨2024, 2, 9⟩
    (a (.ontkenningMoederschap .partner)).nabestaandeKan .kindVanOverledene true dood dood nu = false ∧ (a (.ontkenningVaderschap .partner)).nabestaandeKan .kindVanOverledene true dood dood nu = true ∧
      (a (.ontkenningVaderschap .partner)).nabestaandeKan .ouderVanOverledene true dood dood nu = false ∧ (a (.ontkenningVaderschap .partner)).nabestaandeKan .ouderVanOverledene false dood dood nu = true := by
  decide +kernel

/-- **Zolang de vader leeft, kan zijn kind niet in zijn plaats ontkennen**, en ook na zijn dood niet voordat het andere kind er is. Overleed hij tijdens de zwangerschap, dan kan het vanaf de geboorte. Overleden op 1 juni 2023, geboren op 1 september 2023. -/
theorem art1_201_naOverlijden (a : Aantasting) (n : Nabestaande) (k : Bool) (o b op : Dag) (h : op < o) : a.nabestaandeKan n k o b op = false ∧
    (let a : Aantasting := { soort := .ontkenningVaderschap .partner, feiten := { biologischeOuder := false }, termijn := { geboren := Datum.nr ⟨2023, 9, 1⟩, meerderjarigOp := Datum.nr ⟨2041, 9, 1⟩ } }
     let dood := Datum.nr ⟨2023, 6, 1⟩
     [(⟨2023, 8, 31⟩ : Datum), ⟨2023, 9, 1⟩, ⟨2024, 6, 1⟩, ⟨2024, 6, 2⟩].map (fun d => a.nabestaandeKan .kindVanOverledene true dood dood d.nr) = [false, true, true, false]) := by
  refine ⟨by simp [Aantasting.nabestaandeKan, Nat.not_le.2 h], by decide +kernel⟩

/-- **Voor de kinderen van wie minderjarig overleed, begint het jaar pas op de dag dat hij meerderjarig zou zijn geworden**, of later als zij het later hoorden. Overleden op 1 juni 2023, achttien op 1 januari 2024. -/
theorem art1_201_minderjarig :
    let a : Aantasting := { soort := .ontkenningVaderschap .kind, feiten := { biologischeOuder := false }, termijn := { geboren := Datum.nr ⟨2006, 1, 1⟩, meerderjarigOp := Datum.nr ⟨2024, 1, 1⟩ } }
    let dood := Datum.nr ⟨2023, 6, 1⟩
    a.nabestaandeKan .kindVanOverledene true dood dood (Datum.nr ⟨2025, 1, 1⟩) = true ∧ a.nabestaandeKan .kindVanOverledene true dood dood (Datum.nr ⟨2025, 1, 2⟩) = false ∧
      a.nabestaandeUiterlijk dood (Datum.nr ⟨2024, 3, 1⟩) = Datum.nr ⟨2025, 3, 1⟩ ∧
      { a with soort := .ontkenningVaderschap .partner }.nabestaandeUiterlijk dood dood = Datum.nr ⟨2024, 6, 1⟩ := by decide +kernel

/-- **Ook een vernietiging gaat over op de nabestaanden van de erkenner, met de termijn van zijn wilsgebrek**; het openbaar ministerie laat niets na. -/
theorem art1_205_lid5 :
    let a (s : VerzoekerVernietiging) : Aantasting :=
      { soort := .vernietigingErkenning s, feiten := { grond := .erkenning, biologischeOuder := false },
        termijn := { geboren := Datum.nr ⟨2020, 1, 1⟩, meerderjarigOp := Datum.nr ⟨2038, 1, 1⟩, gebrekOntdekt := some (Datum.nr ⟨2022, 12, 1⟩) } }
    let dood := Datum.nr ⟨2024, 1, 1⟩
    (a (.ouder (some .bedreiging) false)).nabestaandeKan .kindVanOverledene true dood dood dood = true ∧ (a (.ouder (some .bedrog) false)).nabestaandeKan .kindVanOverledene true dood dood dood = false ∧
      (a (.ouder none false)).nabestaandeKan .kindVanOverledene true dood dood dood = false ∧ (a (.openbaarMinisterie true)).nabestaandeKan .kindVanOverledene true dood dood dood = false := by decide +kernel

/-! ## Gerechtelijke vaststelling (art. 1:207) -/

/-- Wie de vaststelling vraagt. -/
@[artikel "1:207" 1, artikel "1:207" 4]
inductive VerzoekerVaststelling where
  | moeder
  | kind
  /-- Een kind van het overleden kind. -/
  | kleinkind
  deriving DecidableEq, Repr

/-- Waarom iemand ouder kan worden verklaard. -/
@[artikel "1:207" 1]
inductive Vaststellingsgrond where
  | verwekker
  /-- "Als levensgezel van de moeder ingestemd [...] met een daad die de verwekking van het kind tot gevolg kan hebben gehad". -/
  | instemmendeLevensgezel
  deriving DecidableEq, Repr

/-- Een verzoek om iemands ouderschap vast te stellen. -/
@[artikel "1:207" 1, artikel "1:207" 2, artikel "1:207" 3, artikel "1:207" 4]
structure Vaststellingsverzoek where
  door : VerzoekerVaststelling
  /-- `none`: geen van beide gronden. -/
  grond : Option Vaststellingsgrond
  ouderGeboren : Datum
  ouderOverleden : Option Datum := none
  /-- De geboortedag van het kind. -/
  geboren : Datum
  kindOverleden : Option Datum := none
  aantalOuders : Nat := 1
  /-- Alle verwantschappen tussen deze persoon en de moeder. -/
  verwantAanMoeder : List Huwelijksverwantschap := []
  /-- Ontheffing van de minister van het verbod van art. 1:41 (lid 2 van dat artikel). -/
  ontheffing : Bool := false
  /-- De dag waarop de moeder wist wie de vermoedelijke verwekker is; `none`: nog niet. -/
  identiteitBekend : Option Datum := some geboren
  /-- De dag waarop zij zijn verblijfplaats kende; `none`: nog niet. -/
  verblijfplaatsBekend : Option Datum := some geboren
  /-- Voor het kleinkind: de dag waarop het hoorde dat het kind was overleden. -/
  overlijdenKindBekend : Option Datum := kindOverleden
  verzoek : Datum
  /-- De dag waarop de rechtbank beslist. -/
  uitspraak : Datum := verzoek
  deriving DecidableEq, Repr

/-- Art. 1:207 lid 2: vaststelling kan niet bij twee ouders, een huwelijksbeletsel naar art. 1:41 of een ouder die bij de uitspraak nog geen zestien is, tenzij hij al is overleden. -/
@[artikel "1:207" 2]
def Vaststellingsverzoek.uitgesloten (v : Vaststellingsverzoek) : Bool :=
  decide (2 ≤ v.aantalOuders) || huwelijkVerboden v.verwantAanMoeder v.ontheffing || (v.ouderOverleden.all (fun d => decide (v.uitspraak.nr < d.nr)) && !v.ouderGeboren.leeftijdBereikt v.uitspraak 16)

/-- Art. 1:207 lid 3: de laatste dag voor de moeder: vijf jaar na de geboorte of, als zij identiteit of verblijfplaats niet kende, vijf jaar na de dag waarop zij beide kende. `none`: zij kent ze nog niet allebei, en er loopt geen
termijn. -/
@[artikel "1:207" 3]
def Vaststellingsverzoek.moederUiterlijk (v : Vaststellingsverzoek) : Option Dag :=
  v.identiteitBekend.bind fun i => v.verblijfplaatsBekend.map fun p => Kalender.jarenLater (max v.geboren.nr (max i.nr p.nr)) 5

/-- Art. 1:207 lid 1, 3 en 4: wie, tot wanneer. De moeder zolang het kind geen zestien is, het kind zonder termijn. Een kind van het overleden kind na dat overlijden, binnen een jaar daarna of nadat het ervan hoorde, en alleen als de ouder bij
het verzoek nog leeft. Gekozen lezing: lid 4 komt naast de rechten van lid 1. De moeder kan dus ook na de dood van het kind binnen haar eigen termijn verzoeken, en een verzoek dat het kind zelf deed, blijft toewijsbaar als het kind voor de uitspraak overlijdt.
Andere lezing: na zijn dood kan alleen nog zijn afstammeling verzoeken. -/
@[artikel "1:207" 1, artikel "1:207" 3, artikel "1:207" 4]
def Vaststellingsverzoek.opTijd (v : Vaststellingsverzoek) : Bool := match v.door with
  | .moeder => !v.geboren.leeftijdBereikt v.verzoek 16 && v.moederUiterlijk.all fun d => decide (v.verzoek.nr ≤ d)
  | .kind => v.kindOverleden.all fun d => decide (v.verzoek.nr ≤ d.nr)
  | .kleinkind => v.ouderOverleden.all (fun d => decide (v.verzoek.nr ≤ d.nr)) &&
      v.kindOverleden.any fun d => decide (d.nr ≤ v.verzoek.nr) && decide (v.verzoek.nr ≤ Kalender.jarenLater (max d.nr ((v.overlijdenKindBekend.getD d).nr)) 1)

/-- Het ouderschap kan worden vastgesteld. -/
@[artikel "1:207" 1, artikel "1:207" 2, artikel "1:207" 3, artikel "1:207" 4]
def Vaststellingsverzoek.toewijsbaar (v : Vaststellingsverzoek) : Bool := v.grond.isSome && !v.uitgesloten && v.opTijd

/-- **Een kind kan het vaderschap van een dode laten vaststellen, een kleinkind niet.** Lid 1 laat het toe "ook indien deze is overleden"; lid 4 vraagt van het kleinkind dat de vader nog leeft. -/
theorem art1_207_kleinkind (v : Vaststellingsverzoek) (d : Datum) (h : v.ouderOverleden = some d) (e : d.nr < v.verzoek.nr) :
    ({ v with door := .kleinkind } : Vaststellingsverzoek).toewijsbaar = false ∧
      ({ v with door := .kind, kindOverleden := none } : Vaststellingsverzoek).toewijsbaar = (v.grond.isSome && !v.uitgesloten) := by
  constructor
  · simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.opTijd, h, Nat.not_le.2 e]
  · simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.opTijd, Vaststellingsverzoek.uitgesloten]

/-- **Een kleinkind heeft een jaar vanaf de dag dat het van het overlijden hoorde**, zolang de ouder nog leeft. Voor het overlijden kan het niets vragen. -/
theorem art1_207_lid4_jaar :
    let v (op : Datum) : Vaststellingsverzoek :=
      { door := .kleinkind, grond := some .verwekker, ouderGeboren := ⟨1950, 1, 1⟩, geboren := ⟨1975, 1, 1⟩, kindOverleden := some ⟨2022, 1, 1⟩, overlijdenKindBekend := some ⟨2023, 2, 9⟩, verzoek := op }
    (v ⟨2024, 2, 9⟩).toewijsbaar = true ∧ (v ⟨2024, 2, 10⟩).toewijsbaar = false ∧ { v ⟨2024, 2, 9⟩ with overlijdenKindBekend := some ⟨2022, 1, 1⟩ }.toewijsbaar = false ∧
      { v ⟨2024, 2, 9⟩ with grond := none }.toewijsbaar = false ∧ (v ⟨2021, 12, 31⟩).toewijsbaar = false := by decide +kernel

/-- **Overlijdt het kind, dan houdt de moeder haar eigen vijf jaar en gaat het verzoek van het kind door**; een nieuw verzoek namens het dode kind kan niet. Kind geboren op 1 januari 2020, overleden op 1 maart 2024. -/
theorem art1_207_kindOverleden :
    let v (door : VerzoekerVaststelling) (verzoek uitspraak : Datum) : Vaststellingsverzoek :=
      { door := door, grond := some .verwekker, ouderGeboren := ⟨1980, 1, 1⟩, geboren := ⟨2020, 1, 1⟩, kindOverleden := some ⟨2024, 3, 1⟩, verzoek := verzoek, uitspraak := uitspraak }
    (v .moeder ⟨2025, 1, 1⟩ ⟨2025, 6, 1⟩).toewijsbaar = true ∧ (v .moeder ⟨2025, 1, 2⟩ ⟨2025, 6, 1⟩).toewijsbaar = false ∧ (v .kind ⟨2024, 2, 1⟩ ⟨2024, 6, 1⟩).toewijsbaar = true ∧ (v .kind ⟨2024, 3, 2⟩ ⟨2024, 6, 1⟩).toewijsbaar = false := by decide +kernel

/-- **Een vader onder de zestien ontkomt aan de vaststelling zolang hij leeft; op zijn zestiende verjaardag kan het alsnog**, en als hij eerder overleed meteen. -/
theorem art1_207_jongeVader :
    let v (uitspraak : Datum) (dood : Option Datum) : Vaststellingsverzoek :=
      { door := .kind, grond := some .verwekker, ouderGeboren := ⟨2008, 2, 9⟩, geboren := ⟨2023, 6, 1⟩, verzoek := ⟨2023, 7, 1⟩, uitspraak := uitspraak, ouderOverleden := dood }
    (v ⟨2024, 2, 8⟩ none).toewijsbaar = false ∧ (v ⟨2024, 2, 9⟩ none).toewijsbaar = true ∧ (v ⟨2024, 2, 8⟩ (some ⟨2023, 6, 15⟩)).toewijsbaar = true := by decide +kernel

/-- **Op de dag van een overlijden kan het nog.** Het kind en het kleinkind kunnen allebei verzoeken op de dag waarop het kind overlijdt, en een vader die op de dag van de uitspraak overlijdt voor hij zestien is, ontkomt niet. Leeft het
kind nog, dan heeft het kleinkind geen verzoek. -/
theorem art1_207_sterfdag :
    let v (door : VerzoekerVaststelling) (kindDood : Option Datum) : Vaststellingsverzoek :=
      { door := door, grond := some .verwekker, ouderGeboren := ⟨1950, 1, 1⟩, geboren := ⟨1975, 1, 1⟩, kindOverleden := kindDood, verzoek := ⟨2024, 3, 1⟩ }
    (v .kind (some ⟨2024, 3, 1⟩)).toewijsbaar = true ∧ (v .kleinkind (some ⟨2024, 3, 1⟩)).toewijsbaar = true ∧ (v .kleinkind none).toewijsbaar = false ∧
      { v .kind none with ouderGeboren := ⟨2009, 1, 1⟩, geboren := ⟨2024, 1, 1⟩, ouderOverleden := some ⟨2024, 3, 1⟩ }.toewijsbaar = true := by decide +kernel

/-- **Kent de moeder de verblijfplaats van de verwekker nog niet, dan loopt haar termijn niet**; daarna heeft zij vijf jaar. Wist zij alles al voor de geboorte, dan telt de geboorte. Vanaf zestien jaar kan alleen het kind nog
verzoeken. Kind geboren op 1 januari 2015. -/
theorem art1_207_lid3_termijn :
    let v (i p : Option Datum) (op : Datum) : Vaststellingsverzoek :=
      { door := .moeder, grond := some .verwekker, ouderGeboren := ⟨1980, 1, 1⟩, geboren := ⟨2015, 1, 1⟩, identiteitBekend := i, verblijfplaatsBekend := p, verzoek := op }
    let bekend : Option Datum := some ⟨2014, 6, 1⟩
    (v bekend none ⟨2022, 6, 1⟩).toewijsbaar = true ∧ (v none bekend ⟨2022, 6, 1⟩).toewijsbaar = true ∧ (v bekend bekend ⟨2020, 1, 1⟩).toewijsbaar = true ∧ (v bekend bekend ⟨2020, 1, 2⟩).toewijsbaar = false ∧
      (v bekend (some ⟨2018, 1, 1⟩) ⟨2023, 1, 1⟩).toewijsbaar = true ∧ (v bekend (some ⟨2018, 1, 1⟩) ⟨2023, 1, 2⟩).toewijsbaar = false ∧ (v bekend none ⟨2031, 1, 1⟩).toewijsbaar = false := by decide +kernel

/-- **Kinderen van een broer en zus houden één ouder**: de erkenning en de gerechtelijke vaststelling stuiten op hetzelfde beletsel van art. 1:41, met dezelfde ontheffing. Voor adoptie door twee mensen samen zie
`art1_227_beletsel`. -/
theorem art1_207_beletsel (v : Vaststellingsverzoek) (e : Erkenning) (h : e.verwantAanMoeder = v.verwantAanMoeder) (o : e.ontheffing = v.ontheffing)
    (b : huwelijkVerboden v.verwantAanMoeder v.ontheffing = true) : v.toewijsbaar = false ∧ e.geldig = false ∧ huwelijkVerboden [{ weg := ⟨1, 1⟩ }] v.ontheffing = true := by
  refine ⟨by simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.uitgesloten, b], by simp [Erkenning.geldig, Erkenning.gebreken, h, o, b], by simp [huwelijkVerboden, art1_41_verboden, Verwantschap.broerOfZus]⟩

/-- **Broer en zus door adoptie met een ontheffing mogen samen ouder zijn**: art. 1:207 lid 2 vraagt of het huwelijk "krachtens artikel 41" niet zou mogen, en dat artikel kent de ontheffing. -/
theorem art1_207_ontheffing (o : Bool) :
    ({ door := .kind, grond := some .verwekker, ouderGeboren := ⟨1980, 1, 1⟩, geboren := ⟨2023, 1, 1⟩, verzoek := ⟨2024, 1, 1⟩,
       verwantAanMoeder := [{ weg := ⟨1, 1⟩, doorAdoptie := true }], ontheffing := o } : Vaststellingsverzoek).toewijsbaar = o := by cases o <;> decide +kernel

/-! ## Staat en bijzondere curator (art. 1:209–1:212) -/

/-- Art. 1:209: is de afstamming in de geboorteakte gelijk aan de feitelijke staat, dan kan een ander haar niet betwisten. -/
@[artikel "1:209"]
def art1_209_betwistbaar (doorAnder staatVolgensAkte : Bool) : Bool := !(doorAnder && staatVolgensAkte)

/-- Wat iemand bij de inroeping van staat kan doen. -/
@[artikel "1:211" 1, artikel "1:211" 2]
inductive Inroepingsrecht where
  /-- Lid 1: een verzoek indienen. -/
  | indienen
  /-- Lid 2: de procedure van het kind voortzetten. -/
  | voortzetten
  deriving DecidableEq, Repr

/-- Wie de staat van het kind inroept. -/
@[artikel "1:211" 1, artikel "1:211" 2]
inductive Inroeper where
  | kind
  | erfgenaam (kindOverleden : Dag) (kindHadVerzocht : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:211: het kind zelf kan altijd inroepen (lid 1 onder a). Zijn erfgenamen kunnen een verzoek indienen als het "gedurende zijn minderjarigheid of binnen drie jaren nadien" is overleden (onder b); had het kind zelf al verzocht,
dan kunnen zij die procedure voortzetten (lid 2). -/
@[artikel "1:211" 1, artikel "1:211" 2]
def Inroeper.rechten (i : Inroeper) (meerderjarigOp : Dag) : List Inroepingsrecht := match i with
  | .kind => [.indienen]
  | .erfgenaam overleden verzocht => (if overleden ≤ Kalender.jarenLater meerderjarigOp 3 then [.indienen] else []) ++ (if verzocht then [.voortzetten] else [])

/-- **Overlijdt iemand op zijn dertigste, dan kunnen zijn erfgenamen zijn lopende zaak afmaken, maar geen nieuwe beginnen.** Tot drie jaar na zijn meerderjarigheid kunnen zij dat wel. -/
theorem art1_211_erfgenamen :
    let m := Datum.nr ⟨2012, 1, 1⟩
    (Inroeper.erfgenaam (Datum.nr ⟨2024, 1, 1⟩) true).rechten m = [.voortzetten] ∧ (Inroeper.erfgenaam (Datum.nr ⟨2024, 1, 1⟩) false).rechten m = [] ∧
      (Inroeper.erfgenaam (Datum.nr ⟨2015, 1, 1⟩) false).rechten m = [.indienen] ∧ (Inroeper.erfgenaam (Datum.nr ⟨2015, 1, 2⟩) false).rechten m = [] ∧ Inroeper.kind.rechten m = [.indienen] := by decide +kernel

/-- Een verzoek over iemands staat. -/
@[artikel "1:209", artikel "1:210", artikel "1:211" 1]
inductive Staatsverzoek where
  | inroeping (door : Inroeper)
  | betwisting (doorAnder staatVolgensAkte : Bool)
  deriving DecidableEq, Repr

/-- De laatste dag van de verjaring. Art. 1:210: het verzoek is "niet aan verjaring onderworpen", dus er is er geen. -/
@[artikel "1:210"]
def Staatsverzoek.laatsteDag : Staatsverzoek → Option Dag
  | .inroeping _ | .betwisting _ _ => none

/-- Kan het verzoek op deze dag worden gedaan (art. 1:209 tot en met 1:211)? -/
@[artikel "1:209", artikel "1:210", artikel "1:211" 1]
def Staatsverzoek.kan (v : Staatsverzoek) (meerderjarigOp op : Dag) : Bool :=
  v.laatsteDag.all (fun d => decide (op ≤ d)) && match v with
    | .inroeping door => (door.rechten meerderjarigOp).contains .indienen
    | .betwisting ander staat => art1_209_betwistbaar ander staat

/-- **Inroeping en betwisting van staat verjaren nooit**: kan het vandaag, dan kan het over een eeuw nog. Een gewone rechtsvordering verjaart na twintig jaar (art. 3:306). -/
theorem art1_210_nooit (v : Staatsverzoek) (m d op later : Dag) : v.kan m op = v.kan m later ∧ (Staatsverzoek.inroeping .kind).kan m op = true ∧
    (Vordering.algemeen d).laatsteDag = some (Kalender.jarenLater d 20) := by
  refine ⟨?_, rfl, rfl⟩
  cases v <;> rfl

/-- **Wie leeft als het kind dat zijn akte noemt, is voor anderen onaantastbaar**; zelf kan hij zijn afstamming wel betwisten. -/
theorem art1_209_ander (m op : Dag) : (Staatsverzoek.betwisting true true).kan m op = false ∧ (Staatsverzoek.betwisting false true).kan m op = true ∧ (Staatsverzoek.betwisting true false).kan m op = true := ⟨rfl, rfl, rfl⟩

/-- Art. 1:212: "In zaken van afstamming wordt het minderjarige kind, optredende als verzoeker of belanghebbende, vertegenwoordigd door een bijzondere curator", die de rechtbank van de zaak benoemt; niet door zijn ouders. -/
@[artikel "1:212"]
def art1_212_bijzondereCurator (zaakVanAfstamming verzoekerOfBelanghebbende : Bool) (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Bool :=
  zaakVanAfstamming && verzoekerOfBelanghebbende && art1_233_minderjarig geboren op meerderjarigVerklaard

/-- **In een zaak over omgang geldt art. 1:212 niet, en na de achttiende verjaardag ook in een afstammingszaak niet.** -/
theorem art1_212_alleenAfstamming (r : Bool) (g op : Datum) : art1_212_bijzondereCurator false r g op = false ∧ art1_212_bijzondereCurator true false g op = false ∧
    art1_212_bijzondereCurator true true ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ = true ∧ art1_212_bijzondereCurator true true ⟨2006, 2, 9⟩ ⟨2024, 2, 9⟩ = false := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel⟩

vereist WetDonorgegevensKunstmatigeBevruchting art "1" voor Donorbevruchting.maaktMoeder omdat "art. 1:198 lid 1 b: kunstmatige donorbevruchting en de verklaring over de onbekende donor"

end Wetgeving.BurgerlijkWetboek
