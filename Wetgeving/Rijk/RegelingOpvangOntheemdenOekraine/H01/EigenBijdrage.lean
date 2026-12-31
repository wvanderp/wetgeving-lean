import Basis.Kalender
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.Toelage

/-!
# Regeling opvang ontheemden Oekraïne: minder toelage en een eigen bijdrage (art. 2b, 7, 8 en 13)

Bron: BWBR0046503, toestand 2026-08-01. Bedragen in eurocent per maand. "Geheel of ten dele" laat het college ruimte; de regels hieronder geven het
hoogste bedrag dat mag.
-/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine

/-- De inkomsten en het gedrag van de meerderjarige ontheemde en zijn meerderjarige gezinsleden, voor art. 7 lid 2 en 4, 8 lid 1 en 13 lid 2. -/
structure Inkomsten where
  /-- a: inkomsten uit arbeid van de ontheemde zelf. -/
  arbeidOntheemde : Nat := 0
  /-- a: inkomsten uit arbeid van meerderjarige gezinsleden. -/
  arbeidGezin : Nat := 0
  /-- b: een loondervingsuitkering of een toeslag op grond van de Toeslagenwet. -/
  uitkering : Nat := 0
  /-- c: twee weken niet voldaan aan verzoeken om informatie. -/
  geenInformatie : Bool := false
  /-- d: inkomsten verborgen en daardoor ten onrechte verstrekkingen gekregen. -/
  verborgen : Bool := false
  deriving DecidableEq, Repr

/-- De inkomsten van onderdeel a en b samen, waar art. 2b lid 2 en 3 mee rekenen. -/
def Inkomsten.totaal (i : Inkomsten) : Nat := i.arbeidOntheemde + i.arbeidGezin + i.uitkering

/-- Art. 7 lid 2, 7 lid 4, 8 lid 1 en 13 lid 2, onder a tot en met d: een van de vier gronden geldt. -/
@[artikel "7" 2, artikel "7" 4, artikel "8" 1, artikel "13" 2]
def grondAtotD (i : Inkomsten) : Bool :=
  decide (0 < i.arbeidOntheemde + i.arbeidGezin) || decide (0 < i.uitkering) || i.geenInformatie || i.verborgen

/-- Art. 2b lid 2: de toelage blijft in elk geval als de inkomsten daarna minder zijn dan 115% van de toelage. -/
@[artikel "2b" 2]
def art2b_lid2_blijftAchterwege (inkomstenDaarna toelage : Nat) : Bool := decide (100 * inkomstenDaarna < 115 * toelage)

/-- Art. 8 lid 2: € 244,22 per meerderjarige, ten hoogste € 488,44. -/
@[artikel "8" 2]
def art8_lid2_vergoeding (meerderjarigen : Nat) : Nat := min (24422 * meerderjarigen) 48844

/-- Art. 2b lid 3: er is geen bijdrage als de inkomsten daarna minder zijn dan 115% van de toelage plus de vergoeding van art. 8 lid 2.
`etenInNatura`: € 260,97 als de opvang voor het eten zorgt, en anders nul; dat telt als inkomsten. -/
@[artikel "2b" 3]
def art2b_lid3_blijftAchterwege (inkomstenDaarna etenInNatura toelage vergoeding : Nat) : Bool :=
  decide (100 * (inkomstenDaarna + etenInNatura) < 115 * toelage + 100 * vergoeding)

/-- Art. 7 lid 2 met 2b lid 1 en 2: het college trekt de toelage in. `onevenredig`: het oordeel van art. 2b lid 1. Intrekken verandert de inkomsten
van onderdeel a en b niet. -/
@[artikel "7" 2, artikel "2b" 1]
def art7_lid2_trektIn (i : Inkomsten) (toelage : Nat) (onevenredig : Bool) : Bool :=
  grondAtotD i && !onevenredig && !art2b_lid2_blijftAchterwege i.totaal toelage

/-- Art. 8 met 2b lid 1 en 3: de bijdrage in de kosten van de opvang die het college ten hoogste in rekening brengt. Lezing: de bijdrage zelf gaat niet
van de inkomsten af voordat zij met de grens worden vergeleken (zie de README). -/
@[artikel "8" 1, artikel "2b" 1]
def art8_bijdrage (i : Inkomsten) (meerderjarigen etenInNatura toelage : Nat) (onevenredig : Bool) : Nat :=
  let v := art8_lid2_vergoeding meerderjarigen
  if grondAtotD i && !onevenredig && !art2b_lid3_blijftAchterwege i.totaal etenInNatura toelage v then v else 0

/-- Art. 7 lid 4 en 5: waar de opvang voor het eten zorgt, komt daar € 260,97 per meerderjarige bij, ten hoogste twee keer. -/
@[artikel "7" 4, artikel "7" 5]
def art7_lid5_etenTenHoogste (meerderjarigen : Nat) : Nat := min meerderjarigen 2 * art10_lid2_volwassene 1

/-- Art. 7 lid 2 en 4, 8 lid 1 en 13 lid 2: "met ingang van de eerstvolgende maand". -/
@[artikel "7" 2, artikel "7" 4, artikel "8" 1, artikel "13" 2]
def eerstvolgendeMaand (d : Datum) : Datum := { d.plusMaanden 1 with dag := 1 }

/-- Art. 7 lid 1 onder b: verlaten, of meer dan 28 dagen in een kalenderjaar weg zonder het college in te lichten. -/
@[artikel "7" 1]
def art7_lid1b_verlaten (definitief : Bool) (dagenAfwezig : Nat) (gemeld : Bool) : Bool :=
  definitief || (decide (28 < dagenAfwezig) && !gemeld)

/-- Art. 13 lid 1 onder b, voor particuliere opvang: hetzelfde, maar zonder uitzondering voor wie het meldt. -/
@[artikel "13" 1]
def art13_lid1b_verlaten (definitief : Bool) (dagenAfwezig : Nat) : Bool := definitief || decide (28 < dagenAfwezig)

/-- Art. 7 lid 6 en 13 lid 3: wat te veel is verstrekt, kan worden teruggevorderd. -/
@[artikel "7" 6, artikel "13" 3]
def terugvordering (verstrekt recht : Nat) : Nat := verstrekt - recht

/-- **Wie alleen is en werkt, betaalt vanaf € 619,98 per maand mee aan de opvang**, en raakt zijn toelage al kwijt vanaf € 375,76. Met eten in natura begint de
bijdrage bij € 359,01. -/
theorem alleenstaande_grenzen :
    let t := art10_toelage ⟨1, 0⟩
    art7_lid2_trektIn { arbeidOntheemde := 37575 } t false = false ∧ art7_lid2_trektIn { arbeidOntheemde := 37576 } t false = true ∧
    art8_bijdrage { arbeidOntheemde := 61997 } 1 0 t false = 0 ∧ art8_bijdrage { arbeidOntheemde := 61998 } 1 0 t false = 24422 ∧
    art8_bijdrage { arbeidOntheemde := 35900 } 1 26097 t false = 0 ∧ art8_bijdrage { arbeidOntheemde := 35901 } 1 26097 t false = 24422 := by decide

/-- **Elk van de vier gronden is op zichzelf genoeg**, al is het voor één cent. Wie niets heeft en niets verzwijgt, valt er niet onder. -/
theorem grondAtotD_elkGenoeg :
    grondAtotD {} = false ∧ grondAtotD { arbeidOntheemde := 1 } = true ∧ grondAtotD { arbeidGezin := 1 } = true ∧
    grondAtotD { uitkering := 1 } = true ∧ grondAtotD { geenInformatie := true } = true ∧ grondAtotD { verborgen := true } = true := by decide

/-- **Wie precies 115% overhoudt, wordt niet beschermd**: art. 2b zegt "minder dan". Bij een toelage van € 100 en een vergoeding van € 50 liggen de grenzen op € 115 en € 165. -/
theorem art2b_preciesOpDeGrens :
    art2b_lid2_blijftAchterwege 11500 10000 = false ∧ art2b_lid2_blijftAchterwege 11499 10000 = true ∧
    art2b_lid3_blijftAchterwege 16500 0 10000 5000 = false ∧ art2b_lid3_blijftAchterwege 16499 0 10000 5000 = true := by decide

/-- **De bijdrage stopt bij twee volwassenen**: een derde maakt haar niet hoger. -/
theorem art8_lid2_maximum (n : Nat) (h : 2 ≤ n) : art8_lid2_vergoeding n = 48844 ∧ art8_lid2_vergoeding 1 = 24422 ∧ art8_lid2_vergoeding 0 = 0 := by
  simp only [art8_lid2_vergoeding]; omega

/-- Voor eten betaalt een gezin nooit meer dan twee keer € 260,97. -/
theorem art7_lid5_grens (n : Nat) (h : 2 ≤ n) : art7_lid5_etenTenHoogste n = 52194 ∧ art7_lid5_etenTenHoogste 1 = 26097 := by
  refine ⟨?_, by decide⟩
  rw [art7_lid5_etenTenHoogste, Nat.min_eq_right h]; rfl

/-- **Wie niets verdient, verliest zijn toelage niet omdat hij geen inlichtingen geeft.** Het vangnet van art. 2b lid 2 en 3 vergelijkt met de inkomsten, en die
zijn dan nul. De gronden c en d hebben dus alleen gevolg als er wel inkomsten zijn en het college die kent. -/
theorem zonderInkomsten_geenGevolg (i : Inkomsten) (n e t : Nat) (o : Bool) (hi : i.totaal = 0) (he : e ≤ art10_lid2_volwassene 1)
    (ht : art10_toelage ⟨1, 0⟩ ≤ t) : art7_lid2_trektIn i t o = false ∧ art8_bijdrage i n e t o = 0 := by
  have he' : e ≤ 26097 := he
  have ht' : 32674 ≤ t := ht
  have h1 : art2b_lid2_blijftAchterwege i.totaal t = true := by simp only [art2b_lid2_blijftAchterwege, hi, decide_eq_true_eq]; omega
  have h2 : art2b_lid3_blijftAchterwege i.totaal e t (art8_lid2_vergoeding n) = true := by
    simp only [art2b_lid3_blijftAchterwege, hi, decide_eq_true_eq]; omega
  simp [art7_lid2_trektIn, art8_bijdrage, h1, h2]

/-- **Wie moet bijdragen, houdt daarna nog ten minste 115% van de toelage over**, als hij zijn eigen eten verzorgt. -/
theorem art8_houdtGenoegOver (i : Inkomsten) (n t : Nat) (o : Bool) (h : art8_bijdrage i n 0 t o ≠ 0) :
    115 * t ≤ 100 * (i.totaal - art8_bijdrage i n 0 t o) := by
  simp only [art8_bijdrage] at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, Bool.not_eq_true', art2b_lid3_blijftAchterwege, decide_eq_false_iff_not] at hc
    have := hc.2; omega
  · exact absurd rfl h

/-- **Bevinding: letterlijk gelezen telt art. 2b lid 3 de bijdrage twee keer.** Het vergelijkt de inkomsten "na toepassing daarvan" met een grens die al met
de bijdrage is verhoogd. Wie na betaling ruim genoeg overhoudt, zoals bij € 700 inkomsten, zou zo toch niets betalen. -/
theorem art2b_lid3_dubbelGeteld :
    let t := art10_toelage ⟨1, 0⟩
    let v := art8_lid2_vergoeding 1
    115 * t ≤ 100 * (70000 - v) ∧ art2b_lid3_blijftAchterwege (70000 - v) 0 t v = true ∧ art2b_lid3_blijftAchterwege 70000 0 t v = false := by decide

/-- Een onevenredig zware uitkomst gaat altijd voor. -/
theorem art2b_lid1_gaatVoor (i : Inkomsten) (n e t : Nat) : art7_lid2_trektIn i t true = false ∧ art8_bijdrage i n e t true = 0 := by
  simp [art7_lid2_trektIn, art8_bijdrage]

/-- **De gevolgen gaan in op de eerste van de volgende maand**, ook over de jaargrens en na de 31e. -/
theorem eerstvolgendeMaand_grenzen :
    eerstvolgendeMaand ⟨2026, 12, 1⟩ = ⟨2027, 1, 1⟩ ∧ eerstvolgendeMaand ⟨2027, 1, 31⟩ = ⟨2027, 2, 1⟩ := by decide

/-- **Wie zijn afwezigheid meldt, houdt zijn plek bij de gemeente, maar kan bij een gastgezin zijn toelage verliezen.** -/
theorem afwezig_verschil (n : Nat) (h : 28 < n) :
    art7_lid1b_verlaten false n true = false ∧ art13_lid1b_verlaten false n = true ∧ art7_lid1b_verlaten false n false = true ∧
    art7_lid1b_verlaten false 28 false = false ∧ art13_lid1b_verlaten false 28 = false := by
  simp [art7_lid1b_verlaten, art13_lid1b_verlaten, h]

/-- Wie definitief vertrekt, meldt of niet, kan de verstrekkingen altijd verliezen. -/
theorem definitiefVertrek (n : Nat) (g : Bool) : art7_lid1b_verlaten true n g = true ∧ art13_lid1b_verlaten true n = true := by
  simp [art7_lid1b_verlaten, art13_lid1b_verlaten]

/-- Er wordt nooit meer teruggevorderd dan er is verstrekt, en na terugbetaling heeft iemand precies waar hij recht op had. -/
theorem terugvordering_grens (v r : Nat) : terugvordering v r ≤ v ∧ (r ≤ v → v - terugvordering v r = r) := by
  simp only [terugvordering]; omega

/-- **Wie alleen is en alleen de vergoeding voor klusjes in de opvang krijgt, betaalt geen bijdrage**, ook al zondert art. 11a lid 4 alleen art. 7 lid 2 uit en niet art. 8.
Vijf weken klussen levert hooguit € 70 op, en dat blijft onder de grens van art. 2b lid 3. -/
theorem art11a_geenBijdrage (weken e : Nat) (o : Bool) (hw : weken ≤ 5) (he : e ≤ art10_lid2_volwassene 1) :
    art8_bijdrage { arbeidOntheemde := weken * art11a_lid3_maximumPerWeek } 1 e (art10_toelage ⟨1, 0⟩) o = 0 := by
  have ht : art10_toelage ⟨1, 0⟩ = 32674 := by decide
  have h : art2b_lid3_blijftAchterwege (Inkomsten.totaal { arbeidOntheemde := weken * art11a_lid3_maximumPerWeek }) e (art10_toelage ⟨1, 0⟩)
      (art8_lid2_vergoeding 1) = true := by
    have he' : e ≤ 26097 := he
    simp only [art2b_lid3_blijftAchterwege, Inkomsten.totaal, art11a_lid3_maximumPerWeek, ht, decide_eq_true_eq]; omega
  simp [art8_bijdrage, h]

end Wetgeving.RegelingOpvangOntheemdenOekraine
