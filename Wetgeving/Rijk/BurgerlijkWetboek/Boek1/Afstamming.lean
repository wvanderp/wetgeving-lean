import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVereisten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid

/-!
# Burgerlijk Wetboek Boek 1, titel 11: afstamming (art. 1:197–1:212)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

`Geboortesituatie.tweedeOuder` rekent uit wie door de geboorte zelf naast de geboortemoeder ouder wordt. Daarna volgen de wegen om dat
ouderschap weg te nemen (ontkenning), te vestigen (erkenning, vaststelling) en een erkenning te vernietigen, elk met zijn termijn.
Een termijn "binnen een jaar na" loopt tot en met dezelfde datum een jaar later; de Algemene termijnenwet verlengt termijnen van een jaar niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:197: een kind, zijn ouders en hun bloedverwanten staan in familierechtelijke betrekking: langs banden die als geboorte tellen. -/
@[artikel "1:197"]
def art1_197_familierechtelijkeBetrekking (s : Stamboom) (a b : Nat) : Bool := (s.verwantschap a b).isSome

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

/-- De partner van de geboortemoeder die vóór de geboorte is overleden. -/
structure OverledenPartner where
  wie : Moederspartner
  overleden : Dag
  /-- Gescheiden van tafel en bed of gescheiden levend, sinds de 306de dag voor de geboorte (man) of sinds de donorbevruchting (vrouw). -/
  gescheidenGeleefd : Bool := false
  /-- De dag waarop de moeder bij de ambtenaar verklaart dat de overledene niet de andere ouder is. -/
  verklaring : Option Dag := none
  deriving DecidableEq, Repr

/-- De omstandigheden rond een geboorte. -/
@[artikel "1:198" 1, artikel "1:198" 2, artikel "1:199"]
structure Geboortesituatie where
  geboren : Dag
  /-- De echtgenoot of geregistreerde partner op het tijdstip van de geboorte. -/
  partner : Option Moederspartner := none
  overledenPartner : Option OverledenPartner := none
  /-- Kunstmatige donorbevruchting met een onbekende donor, met de verklaring van de stichting overgelegd bij de geboorteaangifte; de dag van de bevruchting. -/
  donorbevruchting : Option Dag := none
  deriving DecidableEq, Repr

/-- De ouder naast de geboortemoeder. -/
inductive TweedeOuder where
  | overledene (p : Moederspartner)
  | huidige (p : Moederspartner)
  deriving DecidableEq, Repr

/-- Art. 1:198 lid 2 en 1:199 onder b: de verklaring telt alleen als zij gescheiden leefden en binnen een jaar na de geboorte. -/
@[artikel "1:198" 2, artikel "1:199"]
def OverledenPartner.uitgesloten (o : OverledenPartner) (geboren : Dag) : Bool :=
  o.gescheidenGeleefd && o.verklaring.any fun d => decide (d ≤ Kalender.jarenLater geboren 1)

/-- De overledene geldt als ouder. Een man: overleden binnen 306 dagen voor de geboorte. Een vrouw: overleden na de donorbevruchting. -/
@[artikel "1:198" 1, artikel "1:199"]
def Geboortesituatie.overledeneIsOuder (g : Geboortesituatie) (o : OverledenPartner) : Bool :=
  !o.uitgesloten g.geboren && match o.wie with
    | .man => decide (g.geboren ≤ o.overleden + 306)
    | .vrouw => g.donorbevruchting.any fun d => decide (d ≤ o.overleden)

/-- Art. 1:198 lid 1 onder b en 1:199 onder a en b: wie door de geboorte de tweede ouder is. De overledene gaat voor een nieuwe partner. Een
vrouwelijke partner wordt alleen zo moeder bij donorbevruchting met een onbekende donor; anders moet zij erkennen of adopteren. -/
@[artikel "1:198" 1, artikel "1:198" 2, artikel "1:199"]
def Geboortesituatie.tweedeOuder (g : Geboortesituatie) : Option TweedeOuder :=
  if g.overledenPartner.any g.overledeneIsOuder then g.overledenPartner.map (.overledene ·.wie)
  else match g.partner with
    | some .man => some (.huidige .man)
    | some .vrouw => if g.donorbevruchting.isSome then some (.huidige .vrouw) else none
    | none => none

/-- **Een echtgenoot is vader zonder meer, een echtgenote pas met de verklaring over een onbekende donor.** Bij een bekende donor kan zij erkennen (onder c). -/
theorem art1_198_manEnVrouw (d : Dag) :
    ({ geboren := d, partner := some .man } : Geboortesituatie).tweedeOuder = some (.huidige .man) ∧
      ({ geboren := d, partner := some .vrouw } : Geboortesituatie).tweedeOuder = none := ⟨rfl, rfl⟩

/-- **De 306 dagen gelden alleen voor een overleden man.** Overleed hij 307 dagen voor de geboorte, dan is hij geen vader; een overleden vrouw blijft moeder zolang de bevruchting voor haar dood was. -/
theorem art1_199_grens (d : Nat) :
    ({ geboren := d + 306, overledenPartner := some ⟨.man, d, false, none⟩ } : Geboortesituatie).tweedeOuder = some (.overledene .man) ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.man, d, false, none⟩ } : Geboortesituatie).tweedeOuder = none ∧
      ({ geboren := d + 307, overledenPartner := some ⟨.vrouw, d, false, none⟩, donorbevruchting := some d } : Geboortesituatie).tweedeOuder =
        some (.overledene .vrouw) := by
  simp [Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten]

/-- **Hertrouwt een weduwe tijdens de zwangerschap, dan is haar overleden man de vader, tenzij zij apart leefden en zij dat op tijd verklaart.** Dan
schuift het vaderschap naar haar nieuwe man. -/
theorem art1_199_hertrouwd (d : Nat) :
    ({ geboren := d + 200, partner := some .man, overledenPartner := some ⟨.man, d, true, none⟩ } : Geboortesituatie).tweedeOuder = some (.overledene .man) ∧
      ({ geboren := Datum.nr ⟨2024, 1, 1⟩, partner := some .man,
         overledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, true, some (Datum.nr ⟨2024, 2, 9⟩)⟩ } : Geboortesituatie).tweedeOuder = some (.huidige .man) := by
  constructor
  · simp [Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten]
  · decide +kernel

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

/-- De feiten bij een ontkenning. -/
structure Ontkenningsfeiten where
  biologischeOuder : Bool
  /-- De partner wist vóór het huwelijk of partnerschap van de zwangerschap. -/
  wistVoorHuwelijk : Bool := false
  /-- De partner stemde in met een daad die de verwekking tot gevolg kon hebben, of met de donorbevruchting. -/
  stemdeIn : Bool := false
  /-- De moeder bedroog de partner over de verwekker. -/
  bedrogen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:200 lid 1–4: ontkenning van het vaderschap. Het kind kan altijd; de ouders niet als de man het vooraf wist of instemde, behalve de bedrogen vader. -/
@[artikel "1:200" 1, artikel "1:200" 2, artikel "1:200" 3, artikel "1:200" 4]
def art1_200_kanOntkennen (w : Ontkenner) (f : Ontkenningsfeiten) : Bool :=
  !f.biologischeOuder && match w with
    | .kind => true
    | .geboortemoeder => !(f.wistVoorHuwelijk || f.stemdeIn)
    | .partner => f.bedrogen || !(f.wistVoorHuwelijk || f.stemdeIn)

/-- Art. 1:202a lid 1 en 2: ontkenning van het moederschap. Er is geen uitzondering voor bedrog. -/
@[artikel "1:202a" 1, artikel "1:202a" 2]
def art1_202a_kanOntkennen (w : Ontkenner) (f : Ontkenningsfeiten) : Bool :=
  !f.biologischeOuder && (w == .kind || !(f.wistVoorHuwelijk || f.stemdeIn))

/-- **Vader en duomoeder verschillen in één geval: bedrog.** De bedrogen vader mag ontkennen hoewel hij van de zwangerschap wist; de bedrogen moeder niet. -/
theorem art1_202a_verschil (w : Ontkenner) (f : Ontkenningsfeiten) :
    art1_200_kanOntkennen w f ≠ art1_202a_kanOntkennen w f ↔
      w = .partner ∧ f.biologischeOuder = false ∧ f.bedrogen = true ∧ (f.wistVoorHuwelijk || f.stemdeIn) = true := by
  obtain ⟨a, b, c, d⟩ := f
  cases w <;> revert a b c d <;> decide

/-- Art. 1:200 lid 6 (en 1:205 lid 4): het kind heeft drie jaar nadat het bekend werd met het feit; werd het dat als minderjarige, dan drie jaar na zijn meerderjarigheid. -/
@[artikel "1:200" 6, artikel "1:205" 4]
def art1_200_lid6_kindTot (meerderjarigOp bekend : Dag) : Dag := Kalender.jarenLater (max meerderjarigOp bekend) 3

/-- Art. 1:200 lid 5 en 6: de laatste dag van het verzoek. De moeder heeft een jaar na de geboorte, de vader een jaar nadat hij bekend werd met het vermoeden. -/
@[artikel "1:200" 5, artikel "1:200" 6]
def art1_200_uiterlijk (w : Ontkenner) (geboren meerderjarigOp bekend : Dag) : Dag := match w with
  | .geboortemoeder => Kalender.jarenLater geboren 1
  | .partner => Kalender.jarenLater (max geboren bekend) 1
  | .kind => art1_200_lid6_kindTot meerderjarigOp bekend

/-- Art. 1:202a lid 3 en 4: beide moeders een jaar na de geboorte, het kind drie jaar na zijn meerderjarigheid. Bekendheid telt niet. -/
@[artikel "1:202a" 3, artikel "1:202a" 4]
def art1_202a_uiterlijk (w : Ontkenner) (geboren meerderjarigOp : Dag) : Dag := match w with
  | .geboortemoeder | .partner => Kalender.jarenLater geboren 1
  | .kind => Kalender.jarenLater meerderjarigOp 3

/-- **Wie op zijn dertigste hoort dat zijn ouder niet zijn biologische ouder is, kan een vader nog drie jaar ontkennen, een duomoeder al negen jaar niet meer.**
Voor wie het als kind al wist, zijn de termijnen gelijk. -/
theorem art1_202a_kindtermijn :
    art1_200_uiterlijk .kind (Datum.nr ⟨1994, 2, 9⟩) (Datum.nr ⟨2012, 2, 9⟩) (Datum.nr ⟨2024, 2, 9⟩) = Datum.nr ⟨2027, 2, 9⟩ ∧
      art1_202a_uiterlijk .kind (Datum.nr ⟨1994, 2, 9⟩) (Datum.nr ⟨2012, 2, 9⟩) = Datum.nr ⟨2015, 2, 9⟩ := by decide +kernel

theorem art1_202a_kindtermijn_gelijk (g m b : Nat) (h : b ≤ m) : art1_200_uiterlijk .kind g m b = art1_202a_uiterlijk .kind g m := by
  have : max m b = m := Nat.max_eq_left h
  simp only [art1_200_uiterlijk, art1_200_lid6_kindTot, art1_202a_uiterlijk]
  exact congrArg (Kalender.jarenLater · 3) this

/-- **De moeder verliest haar recht na een jaar, ook als zij het pas later ontdekt; de vader niet.** -/
theorem art1_200_moederEnVader :
    let g := Datum.nr ⟨2015, 1, 1⟩; let nu := Datum.nr ⟨2024, 2, 9⟩
    art1_200_uiterlijk .geboortemoeder g (Datum.nr ⟨2033, 1, 1⟩) nu < nu ∧ nu ≤ art1_200_uiterlijk .partner g (Datum.nr ⟨2033, 1, 1⟩) nu := by decide +kernel

/-- Wie na het overlijden kan ontkennen. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5]
inductive Nabestaande where
  /-- Een afstammeling in de eerste graad van de overledene. -/
  | kindVanOverledene
  | ouderVanOverledene
  deriving DecidableEq, Repr

/-- Art. 1:201 lid 1 en 1:202b lid 1 (een overleden ouder) en 1:201 lid 2 (een overleden kind): alleen als de termijn bij het overlijden nog liep. Ouders van de
overledene alleen bij gebreke van kinderen, en niet bij een overleden kind. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2, artikel "1:205" 5]
def art1_201_kanVerzoeken (n : Nabestaande) (overledeneIsHetKind heeftKinderen termijnLiepNog : Bool) : Bool :=
  termijnLiepNog && match n with
    | .kindVanOverledene => heeftKinderen
    | .ouderVanOverledene => !overledeneIsHetKind && !heeftKinderen

/-- Art. 1:201 lid 1 en 2: de laatste dag. In het algemeen een jaar na het overlijden of de kennisneming daarvan. Overleed het kind minderjarig, dan een jaar nadat het
zelf het verzoek had kunnen doen. Dat is hier gelezen als de dag van zijn achttiende verjaardag; een andere lezing let op de bijzondere curator (art. 1:212), die
het verzoek al eerder kan doen. -/
@[artikel "1:201" 1, artikel "1:201" 2, artikel "1:202b" 1, artikel "1:202b" 2]
def art1_201_uiterlijk (overleden bekend : Dag) (kindMinderjarigTot : Option Dag := none) : Dag :=
  Kalender.jarenLater (max bekend (kindMinderjarigTot.getD overleden)) 1

/-- **Overlijdt een kind zonder zelf kinderen te hebben, dan vervalt de ontkenning namens het kind.** Lid 2 noemt alleen zijn afstammelingen, terwijl lid 1 ook de ouders van een
overleden echtgenoot laat verzoeken. De regel voor een minderjarig overleden kind betreft dus alleen wie zelf al jong ouder was. -/
theorem art1_201_kindZonderKinderen (n : Nabestaande) (t : Bool) : art1_201_kanVerzoeken n true false t = false := by cases n <;> simp [art1_201_kanVerzoeken]

/-- Vermogensrechtelijke afwikkeling na een ontkenning, vernietiging of vaststelling. -/
@[artikel "1:202" 2, artikel "1:202" 3, artikel "1:206" 2, artikel "1:206" 3, artikel "1:207" 5]
inductive Aanspraak where
  | derdeTeGoederTrouw
  | kostenVanVerzorgingOfStudie
  | vruchtgenot
  /-- Een ander voordeel; was de genieter er bij het verzoek nog door gebaat? -/
  | voordeel (nogGebaat : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:202 lid 2 en 3, 1:206 lid 2 en 3 en 1:207 lid 5: wat moet terug? Alleen een voordeel waarmee iemand nog gebaat is. Bij een vaststelling (`vaststelling`) noemt de
tekst de kosten en het vruchtgenot niet. -/
@[artikel "1:202" 2, artikel "1:202" 3, artikel "1:206" 2, artikel "1:206" 3, artikel "1:207" 5]
def Aanspraak.moetTerug : Aanspraak → Bool
  | .derdeTeGoederTrouw | .kostenVanVerzorgingOfStudie | .vruchtgenot => false
  | .voordeel nogGebaat => nogGebaat

/-- Vanaf wanneer een beslissing over ouderschap werkt. -/
@[artikel "1:202" 1, artikel "1:203" 2, artikel "1:206" 1, artikel "1:207" 5]
inductive Afstammingsfeit where
  | ontkenning
  | erkenning
  | vernietigingErkenning
  | vaststelling
  deriving DecidableEq, Repr

/-- Art. 1:202 lid 1, 1:206 lid 1, 1:203 lid 2 en 1:207 lid 5. Ontkenning werkt terug tot de geboorte, vernietiging tot de erkenning ("geacht nimmer gevolg te hebben gehad"). -/
@[artikel "1:202" 1, artikel "1:203" 2, artikel "1:206" 1, artikel "1:207" 5]
def Afstammingsfeit.werktVanaf (a : Afstammingsfeit) (geboren erkend : Dag) : Dag := match a with
  | .ontkenning | .vaststelling => geboren
  | .erkenning | .vernietigingErkenning => erkend

/-- **Wie erkend wordt, is pas vanaf de erkenning kind van zijn vader; wie een vaststelling vraagt, vanaf de geboorte.** -/
theorem art1_207_beterDanErkenning (g e : Nat) (h : g < e) : Afstammingsfeit.vaststelling.werktVanaf g e < Afstammingsfeit.erkenning.werktVanaf g e := h

/-! ## Erkenning (art. 1:203–1:206) -/

/-- Een erkenning. Leeftijden in hele jaren op de dag van de erkenning; een ongeboren kind heeft leeftijd 0. -/
@[artikel "1:203" 1, artikel "1:204" 1, artikel "1:204" 5]
structure Erkenning where
  /-- Akte van de burgerlijke stand of van een notaris. -/
  bijAkte : Bool := true
  leeftijdErkenner : Nat
  leeftijdKind : Nat
  /-- De verwantschap tussen de erkenner en de moeder. -/
  verwantAanMoeder : Option Verwantschap := none
  alleenDoorAdoptie : Bool := false
  ontheffing : Bool := false
  /-- Schriftelijk en vooraf of bij het opmaken van de akte (lid 2), of vervangen door de rechtbank (lid 3 en 4). -/
  toestemmingOuder : Bool
  toestemmingKind : Bool := false
  aantalOuders : Nat := 1
  curateleWegensToestand : Bool := false
  toestemmingKantonrechter : Bool := false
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

/-- De nietigheidsgronden die zich voordoen. Lid 2: toestemming bij de akte volstaat. -/
@[artikel "1:204" 1, artikel "1:204" 2]
def Erkenning.gebreken (e : Erkenning) : List Erkenningsgebrek :=
  (if e.verwantAanMoeder.any (art1_41_verboden · e.alleenDoorAdoptie e.ontheffing) then [.huwelijksbeletsel] else []) ++
  (if e.leeftijdErkenner < 16 then [.jongerDanZestien] else []) ++
  (if e.leeftijdKind < 16 && !e.toestemmingOuder then [.geenToestemmingOuder] else []) ++
  (if 12 ≤ e.leeftijdKind && !e.toestemmingKind then [.geenToestemmingKind] else []) ++
  (if 2 ≤ e.aantalOuders then [.tweeOuders] else [])

/-- Art. 1:203 lid 1 en 1:204 lid 1: een geldige erkenning. -/
@[artikel "1:203" 1, artikel "1:204" 1]
def Erkenning.geldig (e : Erkenning) : Bool := e.bijAkte && e.gebreken.isEmpty

/-- Art. 1:204 lid 5: wie wegens zijn toestand onder curatele staat, mag pas erkennen (of toestemmen) met toestemming van de kantonrechter. -/
@[artikel "1:204" 5]
def Erkenning.magErkennen (e : Erkenning) : Bool := e.geldig && (!e.curateleWegensToestand || e.toestemmingKantonrechter)

/-- **De kantonrechter staat niet bij de nietigheidsgronden.** Wie onder curatele staat en zonder diens toestemming erkent, doet dat in strijd met lid 5, maar lid 1 maakt de
erkenning niet nietig. -/
theorem art1_204_lid5_nietNietig :
    let e : Erkenning := { leeftijdErkenner := 40, leeftijdKind := 1, toestemmingOuder := true, curateleWegensToestand := true }
    e.geldig = true ∧ e.magErkennen = false := by decide

/-- **Van twaalf tot en met vijftien jaar is dubbele toestemming nodig, vanaf zestien telt alleen het kind.** -/
theorem art1_204_leeftijden :
    let e (k : Nat) (o c : Bool) : Erkenning := { leeftijdErkenner := 40, leeftijdKind := k, toestemmingOuder := o, toestemmingKind := c }
    (e 11 true false).geldig = true ∧ (e 12 true false).geldig = false ∧ (e 15 false true).geldig = false ∧ (e 16 false true).geldig = true := by decide

/-- **Een oom kan het kind van zijn nicht erkennen, een broer dat van zijn zus niet.** Art. 1:204 verwijst naar het vaste verbod van art. 1:41, niet naar art. 1:41a. -/
theorem art1_204_verwant (v : Verwantschap) :
    (({ leeftijdErkenner := 40, leeftijdKind := 1, toestemmingOuder := true, verwantAanMoeder := some v } : Erkenning).geldig = !art1_41_verboden v false false) ∧
      art1_41_verboden ⟨1, 1⟩ false false = true ∧ art1_41_verboden ⟨1, 2⟩ false false = false := by
  refine ⟨?_, by decide, by decide⟩
  cases h : art1_41_verboden v false false <;> simp [Erkenning.geldig, Erkenning.gebreken, h]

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

/-- Art. 1:204 lid 3 en 4: de rechtbank kan de toestemming vervangen. Voor de verwekker en de betrokken donor tenzij het de moeder of het kind schaadt; voor de levensgezel alleen als het in het belang van het kind is. -/
@[artikel "1:204" 3, artikel "1:204" 4]
def art1_204_vervangbaar (v : VerzoekerErkenning) (schaadtMoederOfKind inBelangKind : Bool) : Bool := match v with
  | .verwekker | .biologischeVader true => !schaadtMoederOfKind
  | .instemmendeLevensgezel => inBelangKind
  | .biologischeVader false | .ander => false

/-- **De bewijslast ligt anders.** Is er schade noch een aangetoond belang, dan krijgt de verwekker toestemming en de duomoeder niet. -/
theorem art1_204_bewijslast : art1_204_vervangbaar .verwekker false false = true ∧ art1_204_vervangbaar .instemmendeLevensgezel false false = false := ⟨rfl, rfl⟩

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

/-- Art. 1:205 lid 3 en 4: de laatste dag. Voor een ouder een jaar nadat de invloed ophield (bedreiging, misbruik) of de ontdekking (bedrog, dwaling); voor het kind als in art. 1:200 lid 6;
voor het openbaar ministerie geen termijn. -/
@[artikel "1:205" 3, artikel "1:205" 4, artikel "1:205a" 2]
def VerzoekerVernietiging.uiterlijk (v : VerzoekerVernietiging) (opgehoudenOfOntdekt meerderjarigOp bekend : Dag) : Option Dag := match v with
  | .kind _ => some (art1_200_lid6_kindTot meerderjarigOp bekend)
  | .ouder _ _ => some (Kalender.jarenLater opgehoudenOfOntdekt 1)
  | .openbaarMinisterie _ => none

/-! ## Gerechtelijke vaststelling (art. 1:207 en 1:208) -/

/-- Wie de vaststelling vraagt. -/
@[artikel "1:207" 1, artikel "1:207" 4]
inductive VerzoekerVaststelling where
  | moeder
  | kind
  /-- Een kind van het overleden kind. -/
  | kleinkind
  deriving DecidableEq, Repr

/-- Een verzoek om iemands ouderschap vast te stellen. -/
@[artikel "1:207" 1, artikel "1:207" 2, artikel "1:207" 3, artikel "1:207" 4]
structure Vaststellingsverzoek where
  door : VerzoekerVaststelling
  /-- Verwekker, of levensgezel die met de verwekking instemde. -/
  verwekkerOfInstemmend : Bool := true
  overleden : Bool := false
  /-- Leeftijd van de ouder nu of, na zijn overlijden, toen hij stierf. -/
  leeftijdOuder : Nat
  leeftijdKind : Nat
  aantalOuders : Nat := 1
  verwantAanMoeder : Option Verwantschap := none
  geboren : Dag
  /-- De dag waarop de moeder identiteit én verblijfplaats van de verwekker kende, als zij die eerst niet kende. -/
  bekendOp : Option Dag := none
  /-- Voor het kleinkind: de dag waarop het kind stierf of het verzoeker dat hoorde. -/
  overlijdenKindBekend : Option Dag := none
  verzoek : Dag
  deriving DecidableEq, Repr

/-- Art. 1:207 lid 2: vaststelling kan niet bij twee ouders, een huwelijksbeletsel naar art. 1:41 of een ouder onder de zestien, tenzij die al is overleden. -/
@[artikel "1:207" 2]
def Vaststellingsverzoek.uitgesloten (v : Vaststellingsverzoek) : Bool :=
  decide (2 ≤ v.aantalOuders) || v.verwantAanMoeder.any (art1_41_verboden · false false) || (decide (v.leeftijdOuder < 16) && !v.overleden)

/-- Art. 1:207 lid 1, 3 en 4: wie, tot wanneer. Het kind heeft geen termijn. -/
@[artikel "1:207" 1, artikel "1:207" 3, artikel "1:207" 4]
def Vaststellingsverzoek.opTijd (v : Vaststellingsverzoek) : Bool := match v.door with
  | .moeder => decide (v.leeftijdKind < 16) && decide (v.verzoek ≤ Kalender.jarenLater (v.bekendOp.getD v.geboren) 5)
  | .kind => true
  | .kleinkind => !v.overleden && v.overlijdenKindBekend.any fun d => decide (v.verzoek ≤ Kalender.jarenLater d 1)

/-- Het ouderschap kan worden vastgesteld. -/
@[artikel "1:207" 1, artikel "1:207" 2, artikel "1:207" 3, artikel "1:207" 4]
def Vaststellingsverzoek.toewijsbaar (v : Vaststellingsverzoek) : Bool := v.verwekkerOfInstemmend && !v.uitgesloten && v.opTijd

/-- **Een kind kan het vaderschap van een dode laten vaststellen, een kleinkind niet.** Lid 1 laat het toe "ook indien deze is overleden"; lid 4 vraagt van het kleinkind dat de vader nog leeft. -/
theorem art1_207_kleinkind (v : Vaststellingsverzoek) (h : v.overleden = true) : ({ v with door := .kleinkind } : Vaststellingsverzoek).toewijsbaar = false ∧
    ({ v with door := .kind } : Vaststellingsverzoek).toewijsbaar = (v.verwekkerOfInstemmend && !v.uitgesloten) := by
  constructor <;> simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.opTijd, Vaststellingsverzoek.uitgesloten, h]

/-- **Een vader onder de zestien ontkomt levend aan de vaststelling, niet als hij is overleden.** Leeft hij, dan kan het zodra hij zestien is. -/
theorem art1_207_jongeVader (d : Dag) (o : Bool) :
    ({ door := .kind, leeftijdOuder := 15, leeftijdKind := 0, geboren := d, verzoek := d, overleden := o } : Vaststellingsverzoek).toewijsbaar = o := by cases o <;> rfl

/-- **Kinderen van een broer en zus houden één ouder**: erkenning, gerechtelijke vaststelling en (zie `Adoptieverzoek`) samen adopteren stuiten op hetzelfde beletsel van art. 1:41. -/
theorem art1_207_beletsel (v : Vaststellingsverzoek) (w : Verwantschap) (h : v.verwantAanMoeder = some w) (b : art1_41_verboden w false false = true) :
    v.toewijsbaar = false := by simp [Vaststellingsverzoek.toewijsbaar, Vaststellingsverzoek.uitgesloten, h, b]

/-- Art. 1:208: bij de vaststelling kan op verzoek meteen een bijdrage komen: verzorging en opvoeding (art. 1:404) voor een minderjarige, levensonderhoud en studie (art. 1:395a) van 18 tot 21. -/
@[artikel "1:208"]
def art1_208_bijdrage (verzocht : Bool) (leeftijdKind : Nat) : Bool := verzocht && decide (leeftijdKind < 21)

/-! ## Staat en bijzondere curator (art. 1:209–1:212) -/

/-- Art. 1:209: is de afstamming in de geboorteakte gelijk aan de feitelijke staat, dan kan een ander haar niet betwisten. Art. 1:210: betwisting en inroeping verjaren niet. -/
@[artikel "1:209", artikel "1:210"]
def art1_209_betwistbaar (doorAnder staatVolgensAkte : Bool) : Bool := !(doorAnder && staatVolgensAkte)

/-- Art. 1:211: inroeping van staat door het kind; door de erfgenamen als het minderjarig of binnen drie jaar daarna stierf, of om een lopende procedure voort te zetten. -/
@[artikel "1:211" 1, artikel "1:211" 2]
def art1_211_erfgenamen (meerderjarigOp overleden : Dag) (procedureLiep : Bool) : Bool :=
  procedureLiep || decide (overleden ≤ Kalender.jarenLater meerderjarigOp 3)

/-- Art. 1:212: een minderjarig kind heeft in afstammingszaken een bijzondere curator, benoemd door de rechtbank; niet zijn ouders vertegenwoordigen het. -/
@[artikel "1:212"]
def art1_212_bijzondereCurator (geboren op : Datum) (meerderjarigVerklaard : Bool := false) : Bool := art1_233_minderjarig geboren op meerderjarigVerklaard

vereist WetDonorgegevensKunstmatigeBevruchting art "1" voor Geboortesituatie.tweedeOuder omdat "art. 1:198 lid 1 b: kunstmatige donorbevruchting en de verklaring over de onbekende donor"

end Wetgeving.BurgerlijkWetboek
