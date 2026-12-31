import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Basis.Verwijzing
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 1, titel 6: rechten en verplichtingen van echtgenoten (art. 1:81–1:92a)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Bedragen zijn in hele eurocenten. Deze titel geldt ook voor geregistreerde partners (art. 1:80b), niet voor wie van tafel en bed gescheiden is (art. 1:92a).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe het met de relatie staat. -/
@[artikel "1:92a"]
inductive Relatie where
  | gehuwd
  | geregistreerd
  | tafelEnBedGescheiden
  | geeindigd
  deriving DecidableEq, Repr

/-- Art. 1:80b en 1:92a: geldt titel 6? -/
@[artikel "1:92a"]
def Relatie.titel6 : Relatie → Bool
  | .gehuwd | .geregistreerd => true
  | _ => false

/-- Een van de twee echtgenoten of geregistreerde partners. -/
@[artikel "1:87" 1, artikel "1:90" 1]
inductive Huwelijkspartner where
  | eerste
  | tweede
  deriving DecidableEq, Repr

/-- "de andere echtgenoot" -/
@[artikel "1:87" 1, artikel "1:90" 1]
def Huwelijkspartner.ander : Huwelijkspartner → Huwelijkspartner
  | .eerste => .tweede
  | .tweede => .eerste

/-- De plichten van art. 1:81–1:83. -/
@[artikel "1:81", artikel "1:82", artikel "1:83"]
inductive Echtgenotenplicht where
  | getrouwheidHulpEnBijstand
  | hetNodigeVerschaffen
  /-- Art. 1:82: een kind verzorgen en opvoeden, en de kosten daarvan dragen. Gekozen lezing: ook een kind van een van beiden, want de tekst vraagt alleen dat het "tot het gezin" behoort. Andere lezing: alleen
  hun eigen kinderen. -/
  | kinderenInHetGezin (kindVanBeiden minderjarig behoortTotGezin : Bool)
  /-- Art. 1:83: "desgevraagd inlichtingen over het door hen gevoerde bestuur alsmede over de stand van hun goederen en schulden". -/
  | inlichtingen (gevraagd : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:81, 1:82 en 1:83: rust deze plicht nu op hen? -/
@[artikel "1:81", artikel "1:82", artikel "1:83"]
def Echtgenotenplicht.geldt (r : Relatie) (p : Echtgenotenplicht) : Bool :=
  r.titel6 && match p with
    | .getrouwheidHulpEnBijstand | .hetNodigeVerschaffen => true
    | .kinderenInHetGezin _ minderjarig inGezin => minderjarig && inGezin
    | .inlichtingen gevraagd => gevraagd

/-- **Wie niets vraagt, hoeft niets te horen, en voor een kind van achttien geldt art. 1:82 niet meer.** Voor een stiefkind dat in het gezin woont wel (gekozen lezing), voor een kind buiten het gezin niet. -/
theorem art1_82_83_wanneer (b m g v : Bool) :
    (Echtgenotenplicht.inlichtingen v).geldt .gehuwd = v ∧ (Echtgenotenplicht.kinderenInHetGezin b m g).geldt .gehuwd = (m && g) ∧
      (Echtgenotenplicht.kinderenInHetGezin false true true).geldt .geregistreerd = true ∧ Echtgenotenplicht.hetNodigeVerschaffen.geldt .tafelEnBedGescheiden = false ∧
      Echtgenotenplicht.hetNodigeVerschaffen.geldt .gehuwd = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## De kosten van de huishouding (art. 1:84) -/

/-- Verdeel `rest` over twee bedragen naar evenredigheid; is er te weinig, dan gaat alles op. De afronding (naar beneden bij de eerste) komt voor rekening van de tweede. -/
def naarEvenredigheid (rest a b : Nat) : Nat × Nat :=
  if a + b ≤ rest then (a, b) else (rest * a / (a + b), rest - rest * a / (a + b))

theorem naarEvenredigheid_som (rest a b : Nat) : (naarEvenredigheid rest a b).1 + (naarEvenredigheid rest a b).2 = min rest (a + b) := by
  unfold naarEvenredigheid
  split
  · simp; omega
  · have : rest * a / (a + b) ≤ rest := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right a b))
    simp; omega

/-- Wat er is om de huishouding van te betalen. -/
@[artikel "1:84" 1]
structure Draagkracht where
  gemeenInkomen : Nat := 0
  eigenInkomen : Nat × Nat
  gemeenVermogen : Nat := 0
  eigenVermogen : Nat × Nat := (0, 0)
  deriving DecidableEq, Repr

/-- Wat uit elke bron komt. -/
structure Kostenverdeling where
  uitGemeenInkomen : Nat
  uitEigenInkomen : Nat × Nat
  uitGemeenVermogen : Nat
  uitEigenVermogen : Nat × Nat
  deriving DecidableEq, Repr

/-- **Art. 1:84 lid 1: de volgorde**: gemeenschappelijk inkomen, eigen inkomens naar evenredigheid, gemeenschappelijk vermogen, eigen vermogens naar evenredigheid. -/
@[artikel "1:84" 1, artikel "1:84" 2]
def Draagkracht.verdeel (d : Draagkracht) (kosten : Nat) : Kostenverdeling :=
  let a := min kosten d.gemeenInkomen
  let b := naarEvenredigheid (kosten - a) d.eigenInkomen.1 d.eigenInkomen.2
  let r := kosten - a - (b.1 + b.2)
  let c := min r d.gemeenVermogen
  ⟨a, b, c, naarEvenredigheid (r - c) d.eigenVermogen.1 d.eigenVermogen.2⟩

def Kostenverdeling.totaal (k : Kostenverdeling) : Nat :=
  k.uitGemeenInkomen + (k.uitEigenInkomen.1 + k.uitEigenInkomen.2) + k.uitGemeenVermogen + (k.uitEigenVermogen.1 + k.uitEigenVermogen.2)

/-- **Er wordt nooit te veel verdeeld, en alles is gedekt zolang er ergens geld is.** -/
theorem art1_84_totaal (d : Draagkracht) (k : Nat) :
    (d.verdeel k).totaal = min k (d.gemeenInkomen + (d.eigenInkomen.1 + d.eigenInkomen.2) + d.gemeenVermogen + (d.eigenVermogen.1 + d.eigenVermogen.2)) := by
  simp only [Draagkracht.verdeel, Kostenverdeling.totaal, naarEvenredigheid_som]
  omega

/-- **Vermogen blijft buiten schot zolang de inkomens genoeg zijn**: wie rijk is maar niets verdient, betaalt niet mee. -/
theorem art1_84_inkomenEerst (d : Draagkracht) (k : Nat) (h : k ≤ d.gemeenInkomen + (d.eigenInkomen.1 + d.eigenInkomen.2)) :
    (d.verdeel k).uitGemeenVermogen = 0 ∧ (d.verdeel k).uitEigenVermogen.1 + (d.verdeel k).uitEigenVermogen.2 = 0 := by
  simp only [Draagkracht.verdeel, naarEvenredigheid_som]
  omega

/-- Inkomens van € 3000 en € 1000 en kosten van € 2000: € 1500 en € 500. -/
example : ({ eigenInkomen := (300000, 100000) } : Draagkracht).verdeel 200000 = ⟨0, (150000, 50000), 0, (0, 0)⟩ := by decide

/-- Een regeling over deze kosten die de echtgenoten zelf troffen (art. 1:84 lid 3). -/
@[artikel "1:84" 3]
structure Huishoudregeling where
  schriftelijk : Bool
  /-- Wat volgens hun afspraak uit elke bron komt. -/
  verdeling : Kostenverdeling
  deriving DecidableEq, Repr

/-- Art. 1:84 lid 1 en 3: wat er uit elke bron komt. Een afwijkende regeling telt alleen "bij schriftelijke overeenkomst". De wettelijke verdeling "geldt niet voor zover bijzondere omstandigheden zich er tegen
verzetten": `bijzonder` is het deel van de kosten waarvoor dat zo is. Wie dat deel draagt, zegt de wet niet. -/
@[artikel "1:84" 1, artikel "1:84" 3]
def Draagkracht.draagplicht (d : Draagkracht) (kosten bijzonder : Nat) (regeling : Option Huishoudregeling) : Kostenverdeling :=
  match regeling with
  | some r => if r.schriftelijk then r.verdeling else d.verdeel (kosten - bijzonder)
  | none => d.verdeel (kosten - bijzonder)

/-- **Verzetten bijzondere omstandigheden zich voor € 500 van de € 2000, dan geldt de verdeling voor de andere € 1500 gewoon.** Een mondelinge afspraak verandert niets, een schriftelijke alles. -/
theorem art1_84_voorZover (d : Draagkracht) (k b : Nat) (v : Kostenverdeling) :
    (d.draagplicht k b none).totaal = min (k - b) (d.gemeenInkomen + (d.eigenInkomen.1 + d.eigenInkomen.2) + d.gemeenVermogen + (d.eigenVermogen.1 + d.eigenVermogen.2)) ∧
      d.draagplicht k b (some ⟨false, v⟩) = d.draagplicht k b none ∧ d.draagplicht k b (some ⟨true, v⟩) = v ∧
      ({ eigenInkomen := (300000, 100000) } : Draagkracht).draagplicht 200000 50000 none = ⟨0, (112500, 37500), 0, (0, 0)⟩ := ⟨art1_84_totaal .., rfl, rfl, by decide⟩

/-- Art. 1:84 lid 2: hoeveel geld een echtgenoot "ter beschikking" moet stellen "uit de onder hun bestuur staande goederen": wat volgens lid 1 uit zijn eigen inkomen en vermogen komt, en van wat uit het
gemene inkomen en vermogen komt het deel dat hij bestuurt (`gemeenOnderBestuur`). Wat beiden besturen (art. 1:97 lid 1), zoals een gezamenlijke rekening, telt maar één keer mee: bij een van hen, of over hen verdeeld; hoe, zegt de wet niet.
`bijzonder`: het bedrag waarvoor bijzondere omstandigheden zich daartegen verzetten. -/
@[artikel "1:84" 2]
def Kostenverdeling.terBeschikking (k : Kostenverdeling) (wie : Huwelijkspartner) (gemeenOnderBestuur bijzonder : Nat) : Nat :=
  let eigen := match wie with
    | .eerste => k.uitEigenInkomen.1 + k.uitEigenVermogen.1
    | .tweede => k.uitEigenInkomen.2 + k.uitEigenVermogen.2
  eigen + min (k.uitGemeenInkomen + k.uitGemeenVermogen) gemeenOnderBestuur - bijzonder

/-- **Stellen beiden beschikbaar wat van hen komt, dan zijn de kosten gedekt**, als zij samen precies besturen wat er uit het gemene inkomen en vermogen nodig is. Wie niets verdient, niets heeft en niets bestuurt,
hoeft niets te geven. -/
theorem art1_84_lid2_samenGenoeg (k : Kostenverdeling) (a b : Nat) (h : a + b = k.uitGemeenInkomen + k.uitGemeenVermogen) :
    k.terBeschikking .eerste a 0 + k.terBeschikking .tweede b 0 = k.totaal ∧ (⟨a, (b, 0), 0, (0, 0)⟩ : Kostenverdeling).terBeschikking .tweede 0 0 = 0 := by
  simp only [Kostenverdeling.terBeschikking, Kostenverdeling.totaal]
  omega

/-- Wat de rechtbank over de kosten van de huishouding kan beslissen (art. 1:84 lid 4 en 5). -/
@[artikel "1:84" 4, artikel "1:84" 5]
inductive Huishoudverzoek where
  /-- Lid 4: een geschil tussen de echtgenoten over lid 1 tot en met 3. -/
  | geschil
  /-- Lid 5: een beschikking of een onderlinge regeling wijzigen "op grond van veranderde omstandigheden". -/
  | wijziging (veranderdeOmstandigheden : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:84 lid 4 en 5: op verzoek van beide echtgenoten of van een van hen. -/
@[artikel "1:84" 4, artikel "1:84" 5]
def Huishoudverzoek.kan (v : Huishoudverzoek) (verzoekers : List Huwelijkspartner) : Bool :=
  !verzoekers.isEmpty && match v with
    | .geschil => true
    | .wijziging veranderd => veranderd

/-- **Eén echtgenoot kan alleen naar de rechtbank, ook om een afspraak te laten wijzigen, maar voor dat laatste moet er iets zijn veranderd.** -/
theorem art1_84_lid5_veranderd (p : Huwelijkspartner) (ps : List Huwelijkspartner) (v : Bool) :
    Huishoudverzoek.geschil.kan (p :: ps) = true ∧ (Huishoudverzoek.wijziging v).kan (p :: ps) = v ∧ (Huishoudverzoek.wijziging v).kan [] = false := ⟨rfl, rfl, rfl⟩

/-! ## Aansprakelijkheid tegenover derden (art. 1:85 en 1:86) -/

/-- Een beschikking van de rechtbank die een echtgenoot van de aansprakelijkheid ontheft (art. 1:86). Dezelfde eisen gelden voor een beschikking over het bestuur (art. 1:91 lid 2). -/
@[artikel "1:86" 1, artikel "1:86" 2, artikel "1:86" 3, artikel "1:86" 4, artikel "1:91" 2]
structure Ontheffing86 where
  /-- De dag van de beschikking. -/
  beschikking : Dag
  /-- Lid 2: de dag waarop zij is opgeheven, als dat is gebeurd. -/
  opgeheven : Option Dag := none
  /-- Lid 3: de dag van inschrijving in het huwelijksgoederenregister. -/
  ingeschreven : Option Dag
  /-- Lid 4: ook bekend te maken in dagbladen; de dag waarop dat gebeurde. -/
  bekendmaking : Option (Option Dag) := none
  deriving DecidableEq, Repr

/-- Art. 1:86 lid 3 en 4: kan de beschikking op dag `op` worden tegengeworpen aan een derde die haar niet kende? Als na de inschrijving "veertien dagen waren verlopen" (lid 3) en, als dat was bevolen, na de bekendmaking (lid 4). -/
@[artikel "1:86" 3, artikel "1:86" 4]
def Ontheffing86.bekendVoorDerden (o : Ontheffing86) (op : Dag) : Bool :=
  o.ingeschreven.any (fun d => decide (d + 14 < op)) && o.bekendmaking.all fun b => b.any fun d => decide (d ≤ op)

/-- Art. 1:86: werkt de beschikking tegen een derde voor een verbintenis die op dag `op` is aangegaan? Alleen voor verbintenissen die "in het vervolg" zijn aangegaan (lid 1), en tot zij is opgeheven (lid 2).
Tegen wie haar kende meteen; anders volgens lid 3 en 4. -/
@[artikel "1:86" 1, artikel "1:86" 2, artikel "1:86" 3, artikel "1:86" 4]
def Ontheffing86.werktTegen (o : Ontheffing86) (derdeOnkundig : Bool) (op : Dag) : Bool :=
  decide (o.beschikking < op) && o.opgeheven.all (decide <| op ≤ ·) && (!derdeOnkundig || o.bekendVoorDerden op)

/-- Art. 1:85: is de echtgenoot die de verbintenis niet zelf aanging, er "naast de andere voor het geheel" voor aansprakelijk? Voor "de gewone gang van de huishouding", ook uit een arbeidsovereenkomst met huishoudelijk
personeel, tenzij hij een ontheffing heeft. Wie de verbintenis zelf aanging, is altijd aansprakelijk; daarover gaat deze regel niet. `op` en `r`: de dag waarop de verbintenis is aangegaan en de relatie op die dag; een
latere scheiding verandert niets. -/
@[artikel "1:85", artikel "1:86" 1]
def art1_85_aansprakelijk (r : Relatie) (gewoneGangHuishouding : Bool) (ontheffing : Option Ontheffing86) (derdeOnkundig : Bool) (op : Dag) : Bool :=
  r.titel6 && gewoneGangHuishouding && !ontheffing.any (·.werktTegen derdeOnkundig op)

/-- Zonder inschrijving helpt een ontheffing niet tegen een winkelier die er niets van wist. -/
theorem art1_86_ongeregistreerd (o : Ontheffing86) (op : Dag) : art1_85_aansprakelijk .gehuwd true (some { o with ingeschreven := none }) true op = true := by
  simp [art1_85_aansprakelijk, Relatie.titel6, Ontheffing86.werktTegen, Ontheffing86.bekendVoorDerden]

/-- **Een ontheffing werkt alleen vooruit**: voor een schuld van voor de beschikking blijft de echtgenoot aansprakelijk, ook als de winkelier haar kent en ook lang na de inschrijving. Na de opheffing is hij het weer
voor nieuwe schulden. -/
theorem art1_86_inHetVervolg (o : Ontheffing86) (onkundig : Bool) (op : Dag) :
    (op ≤ o.beschikking → art1_85_aansprakelijk .gehuwd true (some o) onkundig op = true) ∧
      (∀ e, o.opgeheven = some e → e < op → art1_85_aansprakelijk .gehuwd true (some o) onkundig op = true) ∧
      (o.beschikking < op → o.opgeheven = none → art1_85_aansprakelijk .gehuwd true (some o) false op = false) := by
  refine ⟨fun h => ?_, fun e he h => ?_, fun h n => ?_⟩
  · simp [art1_85_aansprakelijk, Relatie.titel6, Ontheffing86.werktTegen, Nat.not_lt.2 h]
  · simp [art1_85_aansprakelijk, Relatie.titel6, Ontheffing86.werktTegen, he, Nat.not_le.2 h]
  · simp [art1_85_aansprakelijk, Relatie.titel6, Ontheffing86.werktTegen, n, h]

/-- **Twee weken na de inschrijving is een ontheffing nog niet genoeg; pas daags daarna werkt zij tegen een winkelier die van niets wist**, en als zij in de krant moest, niet voor de dag dat zij daarin stond. Zonder ontheffing is de
echtgenoot gewoon aansprakelijk. -/
theorem art1_86_veertienDagen (b i : Dag) (h : b ≤ i) (o : Bool) :
    let werkt (k : Option (Option Dag)) (op : Dag) := ({ beschikking := b, ingeschreven := some i, bekendmaking := k } : Ontheffing86).werktTegen true op
    werkt none (i + 14) = false ∧ werkt none (i + 15) = true ∧ werkt (some none) (i + 15) = false ∧ werkt (some (some (i + 20))) (i + 19) = false ∧ werkt (some (some (i + 20))) (i + 20) = true ∧
      art1_85_aansprakelijk .gehuwd true none o i = true := by
  have a (n : Nat) (k : 0 < n) : b < i + n := Nat.lt_of_le_of_lt h (Nat.lt_add_of_pos_right k)
  simp [Ontheffing86.werktTegen, Ontheffing86.bekendVoorDerden, art1_85_aansprakelijk, Relatie.titel6, a]

/-- Wat een echtgenoot de rechtbank over zijn aansprakelijkheid kan vragen (art. 1:86 lid 1 en 2). -/
@[artikel "1:86" 1, artikel "1:86" 2]
inductive Ontheffingsverzoek where
  /-- Lid 1: "wanneer daartoe gegronde redenen bestaan". -/
  | verlenen (gegrondeRedenen : Bool)
  /-- Lid 2: "bij veranderde omstandigheden", "op gelijke wijze als zij is tot stand gekomen". -/
  | wijzigenOfOpheffen (veranderdeOmstandigheden : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:86 lid 1 en 2: kan de rechtbank dit bepalen? Alleen "op verzoek van een echtgenoot". -/
@[artikel "1:86" 1, artikel "1:86" 2]
def Ontheffingsverzoek.kan (v : Ontheffingsverzoek) (verzoekVanEchtgenoot : Bool) : Bool :=
  verzoekVanEchtgenoot && match v with
    | .verlenen g => g
    | .wijzigenOfOpheffen w => w

/-- **De rechtbank ontheft niemand uit zichzelf en ook niet zonder reden**; een schuldeiser kan er niet om vragen, ook niet om de opheffing. -/
theorem art1_86_opVerzoek (v : Ontheffingsverzoek) (b : Bool) :
    v.kan false = false ∧ (Ontheffingsverzoek.verlenen b).kan true = b ∧ (Ontheffingsverzoek.wijzigenOfOpheffen b).kan true = b := ⟨rfl, by cases b <;> rfl, by cases b <;> rfl⟩

/-! ## Vergoedingsrechten (art. 1:87) -/

/-- Waarvoor vermogen van een echtgenoot is gebruikt (art. 1:87 lid 1). -/
@[artikel "1:87" 1]
inductive Vermogensgebruik where
  /-- Een goed dat tot een eigen vermogen gaat behoren, is ervan verkregen. -/
  | verkrijging
  /-- Een schuld "ter zake van een tot zijn eigen vermogen behorend goed" is ervan voldaan of afgelost. -/
  | schuldOverGoed
  /-- Iets anders, zoals een vakantie. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:87 lid 1: wie moet vergoeden? De echtgenoot van wie het goed is, als het "ten laste van het vermogen van de andere echtgenoot" is verkregen of afbetaald. `none`: niemand op grond van dit lid. -/
@[artikel "1:87" 1]
def art1_87_schuldenaar (uitVermogenVan goedVan : Huwelijkspartner) (g : Vermogensgebruik) : Option Huwelijkspartner :=
  if uitVermogenVan != goedVan && g != .anders then some goedVan else none

/-- **Wie het huis van de ander helpt betalen, krijgt een vordering; wie zijn eigen huis betaalt of een vakantie, niet.** -/
theorem art1_87_wieAanWie (p : Huwelijkspartner) :
    art1_87_schuldenaar p p.ander .verkrijging = some p.ander ∧ art1_87_schuldenaar p p.ander .schuldOverGoed = some p.ander ∧ art1_87_schuldenaar p p .verkrijging = none ∧
      art1_87_schuldenaar p p.ander .anders = none := by cases p <;> decide

/-- Wat er na de bijdrage met het goed is gebeurd (art. 1:87 lid 3 onder c). -/
@[artikel "1:87" 3]
inductive Vervreemding87 where
  /-- Vervreemd "zonder dat daarvoor andere goederen in de plaats zijn gekomen", bij deze waarde. -/
  | zonderVervanging (waardeToen : Nat)
  /-- Vervreemd, met andere goederen in de plaats; die tellen dan. -/
  | metVervanging
  /-- "het onherroepelijk worden van een begunstiging bij een sommenverzekering of een andere begunstiging bij een beding ten behoeve van een derde", bij deze waarde. -/
  | begunstigingOnherroepelijk (waardeToen : Nat)
  deriving DecidableEq, Repr

/-- Een goed waar vermogen van een ander (of van de gemeenschap) in is gaan zitten. -/
@[artikel "1:87" 2, artikel "1:87" 3]
structure Vergoedingsgoed where
  /-- De hele tegenprestatie bij verkrijging (lid 2 a), of de waarde van het goed bij de aflossing (lid 2 b). -/
  geheel : Nat
  /-- De waarde bij voldoening van de vergoeding, van het goed of van wat ervoor in de plaats kwam. -/
  waardeNu : Nat
  vervreemding : Option Vervreemding87 := none
  /-- Lid 3 a: het vermogen is "met diens toestemming" zo gebruikt. -/
  metToestemming : Bool := true
  /-- Lid 3 b: naar zijn aard bestemd om te worden verbruikt. -/
  verbruikbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:87 lid 2, aanhef, en lid 3 onder c: de waarde die telt: die bij het voldoen van de vergoeding, maar na een vervreemding zonder vervanging "de waarde ten tijde van de vervreemding". -/
@[artikel "1:87" 2, artikel "1:87" 3]
def Vergoedingsgoed.waarde (g : Vergoedingsgoed) : Nat :=
  match g.vervreemding with
  | some (.zonderVervanging w) | some (.begunstigingOnherroepelijk w) => w
  | _ => g.waardeNu

/-- **Art. 1:87 lid 2 en 3: de vergoeding deelt in winst en verlies.** Zonder toestemming is zij minstens het nominale bedrag; bij verbruikbare goederen altijd precies dat. `bijdrage`: het bedrag uit het
vermogen van de ander. -/
@[artikel "1:87" 2, artikel "1:87" 3]
def Vergoedingsgoed.vergoeding (g : Vergoedingsgoed) (bijdrage : Nat) : Nat :=
  let deel := g.waarde * bijdrage / g.geheel
  if g.verbruikbaar then bijdrage else if g.metToestemming then deel else max deel bijdrage

/-- Art. 1:87 lid 4, tweede zin: er is geen vergoeding verschuldigd "voor zover" met de betaling een eigen verbintenis is nagekomen: `nakoming` is dat deel van het `betaald` bedrag. -/
@[artikel "1:87" 4, artikel "1:96b"]
def zonderEigenVerbintenis (vergoeding betaald nakoming : Nat) : Nat := vergoeding * (betaald - nakoming) / betaald

/-- Art. 1:87 lid 4 en 5: is de vergoeding "overeenkomstig het eerste tot en met het vierde lid niet nauwkeurig" vast te stellen, "dan wordt zij geschat". Geschat wordt dus wat er na lid 4 te vergoeden is. Was het hele `betaald` bedrag nakoming van een eigen
verbintenis, dan staat de vergoeding vast op nul en valt er niets te schatten. -/
@[artikel "1:87" 4, artikel "1:87" 5, artikel "1:96b"]
def vastgesteldOfGeschat (vastgesteld : Option Nat) (betaald nakoming schatting : Nat) : Nat :=
  if decide (0 < betaald) && decide (betaald ≤ nakoming) then 0 else vastgesteld.getD schatting

/-- Art. 1:87 lid 4 en 5: wat er verschuldigd is. Echtgenoten kunnen een ander bedrag afspreken (`afspraak`); is er geen goede berekening mogelijk (`goed = none`), dan geldt de schatting, zonder dat daar het deel voor een eigen verbintenis nog af gaat; was alles nakoming, dan is het nul. -/
@[artikel "1:87" 4, artikel "1:87" 5]
def art1_87_verschuldigd (goed : Option Vergoedingsgoed) (bijdrage : Nat) (afspraak : Option Nat) (nakoming schatting : Nat) : Nat :=
  match afspraak with
  | some a => zonderEigenVerbintenis a bijdrage nakoming
  | none => vastgesteldOfGeschat (goed.map fun g => zonderEigenVerbintenis (g.vergoeding bijdrage) bijdrage nakoming) bijdrage nakoming schatting

/-- **Wie zonder toestemming andermans geld gebruikt, draagt het verlies zelf.** -/
theorem art1_87_zonderToestemming (g : Vergoedingsgoed) (b : Nat) (h : g.metToestemming = false) : b ≤ g.vergoeding b := by
  unfold Vergoedingsgoed.vergoeding
  simp only [h]
  split <;> simp <;> omega

/-- **Verkoopt hij het huis voor € 600.000 en is het nu € 800.000 waard, dan telt € 600.000**: een bijdrage van € 100.000 op € 400.000 geeft € 150.000 terug. Kocht hij er een ander huis van, dan telt wat dat nu
waard is. Zonder verkoop deelt de vergoeding in winst en verlies: bij € 300.000 is het € 75.000, maar zonder toestemming € 100.000. -/
theorem art1_87_lid3_vervreemd :
    let huis : Vergoedingsgoed := { geheel := 400000, waardeNu := 800000 }
    { huis with vervreemding := some (.zonderVervanging 600000) }.vergoeding 100000 = 150000 ∧ { huis with vervreemding := some (.begunstigingOnherroepelijk 600000) }.vergoeding 100000 = 150000 ∧
      { huis with vervreemding := some .metVervanging }.vergoeding 100000 = 200000 ∧ huis.vergoeding 100000 = 200000 ∧ { huis with waardeNu := 300000 }.vergoeding 100000 = 75000 ∧
      { huis with waardeNu := 300000, metToestemming := false }.vergoeding 100000 = 100000 ∧ { huis with verbruikbaar := true }.vergoeding 100000 = 100000 := by decide

/-- **Is van de € 100.000 een bedrag van € 40.000 nakoming van een eigen plicht, dan blijft een vergoeding over € 60.000 over**, niet alles en niet niets. Dat geldt ook bij een afgesproken bedrag. In een
schatting is het al verwerkt: die gaat er niet nog eens af. Was alles nakoming, dan is er niets verschuldigd en ook niets te schatten. -/
theorem art1_87_lid4_voorZover (g : Vergoedingsgoed) (a n s : Nat) (k : n < 100000) :
    let huis : Vergoedingsgoed := { geheel := 400000, waardeNu := 400000 }
    art1_87_verschuldigd (some huis) 100000 none 40000 0 = 60000 ∧ art1_87_verschuldigd (some g) 100000 (some 50000) 40000 0 = 30000 ∧ art1_87_verschuldigd none 100000 none n s = s ∧
      art1_87_verschuldigd none 100000 none 100000 s = 0 ∧ art1_87_verschuldigd (some g) 100000 (some a) 100000 0 = 0 := by
  refine ⟨by decide, by simp only [art1_87_verschuldigd, zonderEigenVerbintenis], by simp [art1_87_verschuldigd, vastgesteldOfGeschat, Nat.not_le.2 k], by simp [art1_87_verschuldigd, vastgesteldOfGeschat], by simp only [art1_87_verschuldigd, zonderEigenVerbintenis, Nat.sub_self, Nat.mul_zero, Nat.zero_div]⟩

/-- **Hoe klein het bedrag ook is: was het helemaal nakoming van een eigen verbintenis, dan is er niets verschuldigd, wat de schatting ook zegt.** Was er geen eigen verbintenis, dan blijft de schatting staan, ook als niet vaststaat dat er
iets is betaald (`b = 0`). -/
theorem art1_87_lid4_lid5_schatting (b s : Nat) (h : 0 < b) :
    art1_87_verschuldigd none b none b s = 0 ∧ art1_87_verschuldigd none b none 0 s = s ∧ art1_87_verschuldigd none 0 none 0 s = s := by
  simp [art1_87_verschuldigd, vastgesteldOfGeschat, h, Nat.pos_iff_ne_zero.1 h]

/-! ## Toestemming (art. 1:88 en 1:89) -/

/-- De bestuurder die zich voor een schuld van zijn vennootschap verbindt (art. 1:88 lid 5). -/
@[artikel "1:88" 5]
structure Bestuurdersborg where
  bestuurderVanNvOfBv : Bool := true
  /-- Hij houdt "alleen of met zijn medebestuurders de meerderheid der aandelen". -/
  meerderheidMetMedebestuurders : Bool := true
  /-- De handeling geschiedt "ten behoeve van de normale uitoefening van het bedrijf van die vennootschap". -/
  voorNormaleUitoefening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 5: alle drie de eisen gelden samen. -/
@[artikel "1:88" 5]
def Bestuurdersborg.vrijgesteld (b : Bestuurdersborg) : Bool := b.bestuurderVanNvOfBv && b.meerderheidMetMedebestuurders && b.voorNormaleUitoefening

/-- Een rechtshandeling van een echtgenoot (art. 1:88 lid 1). -/
@[artikel "1:88" 1, artikel "1:88" 4, artikel "1:88" 5]
inductive Handeling88 where
  /-- a: een overeenkomst "strekkende tot vervreemding, bezwaring of ingebruikgeving" of een handeling die het gebruik beëindigt, van de woning die zij samen bewonen of de ander alleen, of van zaken die bij zo'n
  woning of tot de inboedel daarvan behoren. -/
  | woningOfInboedel (bewoondDoorBeidenOfAnder : Bool)
  /-- b: een gift. `pasNaOverlijden`: lid 4, uit te voeren na de dood van de gever; `verzekeringBegunstiging`: lid 4, een begunstiging die al tijdens het leven kan worden aanvaard. -/
  | gift (gebruikelijkEnNietBovenmatig pasNaOverlijden verzekeringBegunstiging : Bool)
  /-- c: borg, hoofdelijk medeschuldenaar, sterkmaking of zekerheid voor een ander. `bestuurder`: hij doet het als bestuurder van een vennootschap (lid 5). -/
  | borgtocht (normaalVoorEigenBedrijf : Bool) (bestuurder : Option Bestuurdersborg)
  /-- d: goederenkrediet (art. 7:84). -/
  | goederenkrediet (hoofdzakelijkVoorEigenBedrijf : Bool)
  | andere
  /-- Een handeling die onder meer onderdelen valt, zoals een schenking van de woning (a en b) of een hypotheek op de woning voor de schuld van een ander (a en c). -/
  | zowel (h ook : Handeling88)
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 1, 4 en 5: valt de handeling onder een van de onderdelen, zonder de uitzondering daarvan? Lid 4 wijkt alleen af van "lid 1, onder b" en lid 5 gaat alleen over "lid 1 onder c"; de andere onderdelen blijven gelden. -/
@[artikel "1:88" 1, artikel "1:88" 4, artikel "1:88" 5]
def Handeling88.vraagtToestemming : Handeling88 → Bool
  | .woningOfInboedel b => b
  | .gift gebruikelijk naDood verzekering => !gebruikelijk && (!naDood || verzekering)
  | .borgtocht normaal bestuurder => !normaal && !bestuurder.any (·.vrijgesteld)
  | .goederenkrediet eigenBedrijf => !eigenBedrijf
  | .andere => false
  | .zowel h ook => h.vraagtToestemming || ook.vraagtToestemming

/-- Is de handeling (ook) een gift? Van belang voor art. 1:89 lid 2. -/
@[artikel "1:88" 1, artikel "1:89" 2]
def Handeling88.isGift : Handeling88 → Bool
  | .gift .. => true
  | .zowel h ook => h.isGift || ook.isGift
  | _ => false

/-- Waarom de echtgenoot de handeling moet verrichten (art. 1:88 lid 2). -/
@[artikel "1:88" 2]
inductive Handelingsplicht where
  | wet
  /-- Een voorafgaande rechtshandeling, zoals de koop bij een levering: was daarvoor toestemming vereist, en is die verleend? -/
  | eerdereHandeling (toestemmingVereist toestemmingVerleend : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 2: neemt deze plicht de eis van toestemming weg? Bij een eerdere handeling alleen als "die toestemming is verleend of niet was vereist". -/
@[artikel "1:88" 2]
def Handelingsplicht.bevrijdt : Handelingsplicht → Bool
  | .wet => true
  | .eerdereHandeling nodig verleend => !nodig || verleend

/-- Wat er toe doet als het huwelijksvermogen onder ander recht valt (art. 1:88 lid 7). -/
@[artikel "1:88" 7]
structure Toepassing88 where
  /-- De andere echtgenoot heeft zijn gewone verblijfplaats in Nederland "ten tijde van het verrichten" van de handeling. -/
  andereInNederland : Bool := true
  /-- Nederlands recht is van toepassing op het huwelijksvermogensstelsel. -/
  nederlandsStelsel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 7: geldt het artikel? Woont de andere echtgenoot in Nederland, dan "ongeacht het recht dat van toepassing is op het huwelijksvermogensstelsel". Woont hij elders, dan zegt dit lid niets.
Gekozen lezing: dan geldt het artikel als het stelsel Nederlands is. Andere lezing: dan geldt het helemaal niet. -/
@[artikel "1:88" 7]
def Toepassing88.geldt (t : Toepassing88) : Bool := t.andereInNederland || t.nederlandsStelsel

/-- Art. 1:88 lid 1, 2, 4, 5 en 7: is de toestemming van de andere echtgenoot nodig? `r`: de relatie op de dag van de handeling. Gekozen lezing van lid 4, tweede zin: een begunstiging die gebruikelijk en niet bovenmatig is,
heeft geen toestemming nodig, want lid 4 wijkt alleen af van lid 1 onder b. Andere lezing: voor een begunstiging "is daarvoor wel toestemming vereist", hoe klein ook. -/
@[artikel "1:88" 1, artikel "1:88" 2, artikel "1:88" 4, artikel "1:88" 5, artikel "1:88" 7]
def Handeling88.toestemmingNodig (r : Relatie) (plicht : Option Handelingsplicht) (h : Handeling88) (t : Toepassing88 := {}) : Bool :=
  r.titel6 && t.geldt && !plicht.any (·.bevrijdt) && h.vraagtToestemming

/-- **Verkocht iemand zijn huis voordat hij trouwde, dan kan hij het daarna leveren zonder zijn echtgenoot; verkocht hij het tijdens het huwelijk zonder toestemming, dan ook voor de levering niet.** -/
theorem art1_88_lid2_levering :
    let levering (p : Option Handelingsplicht) := (Handeling88.woningOfInboedel true).toestemmingNodig .gehuwd p
    levering (some (.eerdereHandeling false false)) = false ∧ levering (some (.eerdereHandeling true true)) = false ∧ levering (some (.eerdereHandeling true false)) = true ∧ levering (some .wet) = false ∧
      levering none = true := by decide

/-- **De directeur met alle aandelen kan zonder zijn echtgenoot borg staan voor zijn bv, maar niet voor de privélening van zijn broer**; en ook niet als hij alleen bestuurder is of alleen aandeelhouder. -/
theorem art1_88_lid5_directeur (b : Bestuurdersborg) :
    (Handeling88.borgtocht false (some b)).toestemmingNodig .gehuwd none = !b.vrijgesteld ∧ (Handeling88.borgtocht false none).toestemmingNodig .gehuwd none = true ∧ ({} : Bestuurdersborg).vrijgesteld = true ∧ { b with voorNormaleUitoefening := false }.vrijgesteld = false ∧
      { b with bestuurderVanNvOfBv := false }.vrijgesteld = false ∧ { b with meerderheidMetMedebestuurders := false }.vrijgesteld = false := by
  simp [Handeling88.toestemmingNodig, Handeling88.vraagtToestemming, Relatie.titel6, Toepassing88.geldt, Bestuurdersborg.vrijgesteld]

/-- **Wie in Nederland woont, is beschermd, ook als op het huwelijksvermogen Turks recht van toepassing is.** Woont ook hij in het buitenland, dan niet, maar met een
Nederlands stelsel wel (gekozen lezing). -/
theorem art1_88_lid7_nederland (h : Handeling88) (p : Option Handelingsplicht) (r : Relatie) (n : Bool) :
    h.toestemmingNodig r p ⟨true, n⟩ = h.toestemmingNodig r p ∧ h.toestemmingNodig r p ⟨false, false⟩ = false ∧ h.toestemmingNodig r p ⟨false, true⟩ = h.toestemmingNodig r p := by simp [Handeling88.toestemmingNodig, Toepassing88.geldt]

/-- **Een kleine begunstiging in een levensverzekering kan zonder toestemming, een grote niet** (gekozen lezing), terwijl een grote schenking die pas na het overlijden wordt uitgevoerd dat wel kan. -/
theorem art1_88_lid4_begunstiging (gebruikelijk : Bool) :
    (Handeling88.gift gebruikelijk true true).toestemmingNodig .gehuwd none = !gebruikelijk ∧ (Handeling88.gift gebruikelijk true false).toestemmingNodig .gehuwd none = false := by cases gebruikelijk <;> decide

/-- Hoe het met de toestemming staat (art. 1:88 lid 3 en 6). -/
@[artikel "1:88" 3, artikel "1:88" 6]
structure Toestemming88 where
  gegeven : Bool := false
  schriftelijkOfElektronisch : Bool := false
  /-- De wet schrijft voor de handeling een vorm voor. -/
  wetEistVorm : Bool := false
  /-- Lid 6: de beslissing van de rechtbank; `some true`: in plaats van de toestemming, `some false`: geweigerd. -/
  rechtbank : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 1:88 lid 3: heeft de andere echtgenoot zelf geldig toegestemd? -/
@[artikel "1:88" 3]
def Toestemming88.zelfGegeven (t : Toestemming88) : Bool := t.gegeven && (!t.wetEistVorm || t.schriftelijkOfElektronisch)

/-- Art. 1:88 lid 6: kan de beslissing van de rechtbank worden ingeroepen? Als de ander "in de onmogelijkheid verkeert zijn wil te verklaren of zijn toestemming niet verleent"; in beide gevallen is er geen geldige toestemming. -/
@[artikel "1:88" 6]
def Toestemming88.naarRechtbank (t : Toestemming88) : Bool := !t.zelfGegeven

/-- Art. 1:88 lid 3 en 6: is de toestemming of de beslissing die haar vervangt er? -/
@[artikel "1:88" 3, artikel "1:88" 6]
def Toestemming88.inOrde (t : Toestemming88) : Bool := t.zelfGegeven || (t.naarRechtbank && t.rechtbank == some true)

/-- Art. 1:89 lid 1 en 2: is de handeling vernietigbaar door deze echtgenoot? Een wederpartij te goeder trouw is beschermd, behalve wie een gift kreeg. De echtgenoot die zelf handelde kan het nooit. `r`: de relatie op de
dag van de handeling. Een later einde van het huwelijk of een scheiding van tafel en bed heeft "geen invloed op de bevoegdheid [...], die voordien was ontstaan" (lid 3). -/
@[artikel "1:89" 1, artikel "1:89" 2, artikel "1:89" 3]
def art1_89_vernietigbaar (r : Relatie) (plicht : Option Handelingsplicht) (toestemming : Toestemming88) (wederpartijTeGoederTrouw doorAndereEchtgenoot : Bool) (h : Handeling88) (t : Toepassing88 := {}) : Bool :=
  doorAndereEchtgenoot && h.toestemmingNodig r plicht t && !toestemming.inOrde && (!wederpartijTeGoederTrouw || h.isGift)

/-- **Goede trouw redt de koper van het huis, niet de ontvanger van een grote gift.** -/
theorem art1_89_gift :
    art1_89_vernietigbaar .gehuwd none {} true true (.woningOfInboedel true) = false ∧
      art1_89_vernietigbaar .gehuwd none {} true true (.gift false false false) = true := by decide

/-- **De directeur kan zonder zijn echtgenoot borg staan voor zijn bv, maar geen hypotheek op hun woning geven voor een schuld van die bv.** Schenkt iemand de woning om na zijn dood te leveren, dan is ook daarvoor toestemming nodig, en de
begiftigde te goeder trouw is niet beschermd; een koper van de woning wel. Een gebruikelijk cadeau uit de inboedel valt nog steeds onder a. -/
theorem art1_88_meerOnderdelen (w : Bool) :
    let vernietigbaar (h : Handeling88) := art1_89_vernietigbaar .gehuwd none {} true true h
    let schenking : Handeling88 := .zowel (.woningOfInboedel w) (.gift false true false)
    (Handeling88.zowel (.woningOfInboedel w) (.borgtocht false (some {}))).toestemmingNodig .gehuwd none = w ∧ schenking.toestemmingNodig .gehuwd none = w ∧ vernietigbaar schenking = w ∧ vernietigbaar (.woningOfInboedel w) = false ∧
      vernietigbaar (.zowel (.woningOfInboedel true) (.borgtocht false (some {}))) = false ∧ vernietigbaar (.zowel (.gift true false false) (.woningOfInboedel w)) = w := by cases w <;> decide

/-- **Een mondeling ja telt niet als de wet voor de handeling een vorm eist, en een weigering van de rechtbank ook niet**; alleen de beslissing die de toestemming vervangt, maakt de handeling onaantastbaar. -/
theorem art1_88_lid3_mondeling :
    let huis (t : Toestemming88) := art1_89_vernietigbaar .gehuwd none t false true (.woningOfInboedel true)
    huis { gegeven := true, wetEistVorm := true } = true ∧ huis { gegeven := true, wetEistVorm := true, schriftelijkOfElektronisch := true } = false ∧ huis { gegeven := true } = false ∧
      huis { rechtbank := some false } = true ∧ huis { rechtbank := some true } = false ∧ ({ gegeven := true, wetEistVorm := true } : Toestemming88).naarRechtbank = true := by decide

/-- **Voor wat iemand na de scheiding doet, ook van tafel en bed, is geen toestemming meer nodig.** Over handelingen van daarvoor zegt dit niets (art. 1:89 lid 3). -/
theorem art1_88_alleenPartners (h : Handeling88) (p : Option Handelingsplicht) (t : Toepassing88) :
    h.toestemmingNodig .geeindigd p t = false ∧ h.toestemmingNodig .tafelEnBedGescheiden p t = false := by
  simp [Handeling88.toestemmingNodig, Relatie.titel6]

/-- Hoe de andere echtgenoot vernietigt (art. 1:89 lid 1 en 4). Wederpartij is ook wie volgens art. 3:56 mede als partij geldt, zoals de verhuurder aan wie de huur van de woning is opgezegd (art. 1:88 lid 1 onder a). -/
@[artikel "1:89" 1, artikel "1:89" 4]
inductive Vernietigingsweg89 where
  | verklaring (aanWederpartijen aanHandelendeEchtgenoot : Bool)
  | vordering (tegenWederpartijen tegenHandelendeEchtgenoot : Bool)
  | verweer
  deriving DecidableEq, Repr

/-- Art. 1:89 lid 4: de verklaring of vordering hoeft "in afwijking van de artikelen 50 lid 1 en 51 lid 2 van Boek 3 niet mede te worden gericht tot de echtgenoot die de handeling heeft verricht". Voor Boek 3 zijn alle
partijen dus bereikt als alle wederpartijen dat zijn. -/
@[artikel "1:89" 4]
def Vernietigingsweg89.volgensBoek3 : Vernietigingsweg89 → Vernietigingsweg
  | .verklaring wederpartijen _ => .verklaring { partijen := wederpartijen }
  | .vordering wederpartijen _ => .vordering { partijen := wederpartijen }
  | .verweer => .verweer

/-- Een beroep op de vernietigingsgrond van art. 1:89. -/
@[artikel "1:89" 1, artikel "1:89" 3, artikel "1:89" 4]
structure Beroep89 where
  weg : Vernietigingsweg89
  /-- De dag waarop de andere echtgenoot van de handeling hoorde. -/
  bekend : Option Dag
  op : Dag
  /-- Lid 3, tweede zin: hij is door het einde van het huwelijk of de scheiding van tafel en bed zelf schuldenaar uit de handeling geworden. -/
  schuldenaarDoorEinde : Bool := false
  /-- Art. 3:50 lid 2: de handeling over een registergoed leidde tot een inschrijving of een leveringsakte. -/
  registergoedMetAkteOfInschrijving : Bool := false
  /-- Art. 3:50 lid 2: alle wederpartijen berusten in de vernietiging. -/
  wederpartijenBerusten : Bool := false
  /-- Art. 3:50 lid 2: de echtgenoot die de handeling verrichtte, berust ook. Dat blijft nodig: lid 4 wijkt alleen af "van de artikelen 50 lid 1 en 51 lid 2". -/
  handelendeEchtgenootBerust : Bool := false
  bevestigdOp : Option Dag := none
  keuzetermijn : Option Bevestigingstermijn := none
  /-- Stuitingen van de verjaring, op volgorde (art. 3:316–3:319). -/
  stuitingen : List Stuiting := []
  /-- De dag waarop een eerder beroep slaagde; daarna valt er niets meer te bevestigen of te kiezen (art. 3:55). -/
  eerderVernietigdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Het beroep van art. 1:89 als poging in de zin van Boek 3, met een andere grond (art. 3:52 lid 1 onder d). Gekozen lezing: de bevoegdheid komt de echtgenoot pas "ten dienste" als hij van de handeling weet, en dan
beginnen de drie jaar. Andere lezing: zij beginnen bij de handeling zelf. -/
@[artikel "1:89" 1, artikel "1:89" 4]
def Beroep89.poging (b : Beroep89) : Vernietigingspoging :=
  { weg := b.weg.volgensBoek3, grond := .andere b.bekend, op := b.op, registergoedMetAkteOfInschrijving := b.registergoedMetAkteOfInschrijving, berusting := { partijen := b.wederpartijenBerusten && b.handelendeEchtgenootBerust },
    bevestigdOp := b.bevestigdOp, keuzetermijn := b.keuzetermijn, stuitingen := b.stuitingen, eerderVernietigdOp := b.eerderVernietigdOp }

/-- Art. 1:89 lid 1, 3 en 4: slaagt het beroep, als de handeling vernietigbaar is? Werd hij door het einde van het huwelijk schuldenaar, dan kan hij zich ook niet meer verweren na de drie jaar: art. 3:51 lid 3 geldt voor
hem "slechts, zolang de termijn van artikel 52 lid 1 van Boek 3 niet is verstreken". Gekozen lezing: een stuiting schuift ook die termijn op. Andere lezing: dan tellen alleen de eerste drie jaar. Had hij de handeling al vernietigd, dan is er
geen schuld meer en blijft het verweer mogelijk. -/
@[artikel "1:89" 1, artikel "1:89" 3, artikel "1:89" 4]
def Beroep89.slaagt (b : Beroep89) : Bool := b.poging.slaagt && !(b.schuldenaarDoorEinde && b.weg == .verweer && b.eerderVernietigdOp.all (b.op < ·) && isVerjaard b.poging.laatsteDag b.op)

/-- **Wie drie jaar wacht nadat hij van de borgtocht van zijn echtgenoot hoorde, kan niet meer vernietigen, maar zich nog wel verweren als de bank komt**, tenzij hij door de scheiding zelf schuldenaar werd: dan
kan ook dat alleen binnen de drie jaar. -/
theorem art1_89_naDrieJaar :
    let b (weg : Vernietigingsweg89) (op : Datum) : Beroep89 := { weg, bekend := some (Datum.nr ⟨2020, 5, 1⟩), op := op.nr }
    (b (.verklaring true false) ⟨2024, 2, 9⟩).slaagt = false ∧ (b .verweer ⟨2024, 2, 9⟩).slaagt = true ∧ { b .verweer ⟨2024, 2, 9⟩ with schuldenaarDoorEinde := true }.slaagt = false ∧
      { b .verweer ⟨2023, 5, 1⟩ with schuldenaarDoorEinde := true }.slaagt = true ∧ (b (.verklaring true false) ⟨2023, 5, 1⟩).slaagt = true := by decide +kernel

/-- **Een brief aan de koper is genoeg, de eigen echtgenoot hoeft er geen te krijgen** (lid 4); een brief aan alleen de echtgenoot helpt niet. Is het huis al geleverd, dan werkt de brief alleen als zowel de koper
als de eigen echtgenoot erin berust; anders is een vordering nodig (art. 3:50 lid 2). -/
theorem art1_89_lid4_alleenDeKoper (dag : Dag) (e koper verkoper : Bool) :
    let b : Beroep89 := { weg := .verklaring true e, bekend := none, op := dag }
    b.slaagt = true ∧ { b with weg := .verklaring false e }.slaagt = false ∧ { b with registergoedMetAkteOfInschrijving := true }.slaagt = false ∧
      { b with registergoedMetAkteOfInschrijving := true, weg := .vordering true e }.slaagt = true ∧ { b with registergoedMetAkteOfInschrijving := true, wederpartijenBerusten := koper, handelendeEchtgenootBerust := verkoper }.slaagt = (koper && verkoper) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cases koper <;> cases verkoper <;> rfl

/-- **Heeft zij de borgtocht al met een brief aan de bank vernietigd, dan hoeft zij niet nog eens te kiezen**: een termijn die de bank daarna stelt, mag zij laten verlopen. Ook als zij door de scheiding zelf schuldenaar werd, kan zij zich na de drie jaar
nog op die vernietiging beroepen. Bereikte de brief de bank niet, dan kost zwijgen haar het beroep wel. -/
theorem art1_89_eerderVernietigd :
    let brief (aan : Bool) : Beroep89 := { weg := .verklaring aan false, bekend := some 10, op := 10 }
    let later (aan : Bool) : Beroep89 := { brief aan with weg := .verweer, op := 27, eerderVernietigdOp := if (brief aan).slaagt then some 10 else none }
    let termijn : Option Bevestigingstermijn := some { gesteldOp := 11, tot := 20 }
    { later true with keuzetermijn := termijn }.slaagt = true ∧ { later false with keuzetermijn := termijn }.slaagt = false ∧ { later true with bevestigdOp := some 12 }.slaagt = true ∧ { later false with bevestigdOp := some 12 }.slaagt = false ∧
      { later true with op := 5000, schuldenaarDoorEinde := true }.slaagt = true ∧ { later false with op := 5000, schuldenaarDoorEinde := true }.slaagt = false := by decide +kernel

/-- **Wie binnen de drie jaar naar de rechter stapt, houdt de vernietiging open**: na een dagvaarding op 1 juni 2022 lopen er drie nieuwe jaren, ook voor het verweer van wie door de scheiding zelf schuldenaar werd. -/
theorem art1_89_gestuit :
    let b (weg : Vernietigingsweg89) (gestuit : Bool) (op : Datum) : Beroep89 :=
      { weg, bekend := some (Datum.nr ⟨2020, 5, 1⟩), op := op.nr, schuldenaarDoorEinde := true, stuitingen := if gestuit then [⟨Datum.nr ⟨2022, 6, 1⟩, .nieuweTermijn (Datum.nr ⟨2022, 6, 1⟩)⟩] else [] }
    [Vernietigingsweg89.verklaring true false, .vordering true false, .verweer].all fun weg =>
      (b weg true ⟨2025, 6, 1⟩).slaagt && !(b weg true ⟨2025, 6, 2⟩).slaagt && !(b weg false ⟨2025, 6, 1⟩).slaagt := by decide +kernel

/-- Art. 1:89 lid 5: wie een beroep op de vernietigingsgrond heeft gedaan, "kan tevens alle uit de nietigheid voortvloeiende rechtsvorderingen instellen" (`uitNietigheid`), zoals het terugvorderen van wat is geleverd. `vernietigbaar`: volgens lid 1
en 2 (`art1_89_vernietigbaar`); zonder dat levert het beroep niets op. -/
@[artikel "1:89" 5]
def Beroep89.vorderingen (b : Beroep89) (vernietigbaar : Bool) (uitNietigheid : List String) : List String := if vernietigbaar && b.slaagt then uitNietigheid else []

/-- **De echtgenoot die een gift van tijdens het huwelijk na de scheiding vernietigt, kan het geld ook zelf terugvorderen**, als hij op tijd is. Was de handeling een verkoop van de woning aan een koper te goeder trouw, dan valt er niets terug te
vorderen. -/
theorem art1_89_lid5_zelfTerugvorderen (v : List String) :
    let b (op : Datum) : Beroep89 := { weg := .verklaring true false, bekend := some (Datum.nr ⟨2023, 3, 1⟩), op := op.nr }
    let vernietigbaar := art1_89_vernietigbaar .gehuwd none {} true true
    (b ⟨2025, 6, 1⟩).vorderingen (vernietigbaar (.gift false false false)) v = v ∧ (b ⟨2026, 6, 1⟩).vorderingen (vernietigbaar (.gift false false false)) v = [] ∧
      (b ⟨2025, 6, 1⟩).vorderingen (vernietigbaar (.woningOfInboedel true)) v = [] := by
  have h : ({ weg := .verklaring true false, bekend := some (Datum.nr ⟨2023, 3, 1⟩), op := Datum.nr ⟨2025, 6, 1⟩ } : Beroep89).slaagt = true := by decide +kernel
  have h' : ({ weg := .verklaring true false, bekend := some (Datum.nr ⟨2023, 3, 1⟩), op := Datum.nr ⟨2026, 6, 1⟩ } : Beroep89).slaagt = false := by decide +kernel
  have g : art1_89_vernietigbaar .gehuwd none {} true true (.gift false false false) = true ∧ art1_89_vernietigbaar .gehuwd none {} true true (.woningOfInboedel true) = false := by decide
  exact ⟨by simp [Beroep89.vorderingen, h, g.1], by simp [Beroep89.vorderingen, h'], by simp [Beroep89.vorderingen, g.2]⟩

/-- Echtgenoten en geregistreerde partners tellen voor de verlenging van de verjaring (art. 3:321 lid 1 onder a en g) precies zolang titel 6 voor hen geldt: niet na een scheiding van tafel en bed. -/
@[artikel "3:321" 1]
def Relatie.verlengtVerjaring (r : Relatie) : Bool := r.titel6

/-- **Tussen echtgenoten loopt een vordering niet vol, maar na een scheiding van tafel en bed wel**, hoewel zij dan nog getrouwd zijn. -/
theorem art3_321_tafelEnBed (r : Relatie) : r.verlengtVerjaring = true ↔ r = .gehuwd ∨ r = .geregistreerd := by cases r <;> decide

/-! ## Bestuur (art. 1:90–1:92) -/

/-- Wat besturen omvat (art. 1:90 lid 2). -/
@[artikel "1:90" 2]
inductive Bestuursbevoegdheid where
  | beschikken
  | beheren
  /-- "feitelijke handelingen te verrichten en toe te laten" -/
  | feitelijkHandelen
  deriving DecidableEq, Repr

/-- Wat een echtgenoot met een goed wil doen. -/
@[artikel "1:90" 2]
inductive Goedgebruik where
  | besturen (b : Bestuursbevoegdheid)
  /-- "genot en gebruik"; `volgensHuwelijksverhouding`: het komt hem "overeenkomstig de huwelijksverhouding" toe. -/
  | genotEnGebruik (volgensHuwelijksverhouding : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:90 lid 2: mag `wie` dit, als `bestuurder` het goed bestuurt? Het bestuur omvat alle bevoegdheden over het goed, "onverminderd de bevoegdheden tot genot en gebruik" van de andere echtgenoot. -/
@[artikel "1:90" 2]
def Goedgebruik.mag (g : Goedgebruik) (bestuurder wie : Huwelijkspartner) : Bool :=
  wie == bestuurder || match g with
    | .besturen _ => false
    | .genotEnGebruik verhouding => verhouding

/-- **De ander mag in de auto rijden, maar hem niet verkopen of verhuren.** -/
theorem art1_90_lid2_genot (p : Huwelijkspartner) (b : Bestuursbevoegdheid) (g : Goedgebruik) :
    (Goedgebruik.besturen b).mag p p.ander = false ∧ (Goedgebruik.genotEnGebruik true).mag p p.ander = true ∧ g.mag p p = true := by
  cases p <;> simp [Goedgebruik.mag, Huwelijkspartner.ander]

/-- Art. 1:91 lid 1: wanneer de rechtbank het bestuur aan de andere echtgenoot kan geven: onmogelijkheid, of ernstig tekortschieten bij goederen van de gemeenschap. Voor de eigen goederen is tekortschieten geen
grond. -/
@[artikel "1:91" 1]
def art1_91_kanOpdragen (verzoekAndereEchtgenoot onmogelijkheid ernstigTekort goedVanGemeenschap : Bool) : Bool :=
  verzoekAndereEchtgenoot && (onmogelijkheid || (ernstigTekort && goedVanGemeenschap))

/-- Wie de rechtbank oproept. -/
@[artikel "1:91" 3]
inductive Opgeroepene91 where
  | echtgenoot (p : Huwelijkspartner)
  /-- De vertegenwoordiger die de echtgenoot die niet kan besturen zelf heeft aangesteld. -/
  | aangesteldeVertegenwoordiger
  deriving DecidableEq, Repr

/-- Art. 1:91 lid 3: "beide echtgenoten en, zo de in lid 1 eerstgenoemde echtgenoot een vertegenwoordiger heeft aangesteld, ook deze". -/
@[artikel "1:91" 3]
def art1_91_oproepen (vertegenwoordigerAangesteld : Bool) : List Opgeroepene91 :=
  [.echtgenoot .eerste, .echtgenoot .tweede] ++ if vertegenwoordigerAangesteld then [.aangesteldeVertegenwoordiger] else []

/-- **Ook wie zijn goederen niet kan besturen, wordt opgeroepen, met zijn vertegenwoordiger als hij die heeft.** De ander kan het bestuur over zijn eigen goederen niet krijgen omdat hij het slecht doet. -/
theorem art1_91_oproeping (v t : Bool) (p : Huwelijkspartner) :
    .echtgenoot p ∈ art1_91_oproepen v ∧ (.aangesteldeVertegenwoordiger ∈ art1_91_oproepen v ↔ v = true) ∧ art1_91_kanOpdragen true false t false = false ∧ art1_91_kanOpdragen true true false t = true := by
  cases v <;> cases p <;> cases t <;> decide

/-- De opdracht van de rechtbank aan de andere echtgenoot om te besturen (art. 1:91). -/
@[artikel "1:91" 1, artikel "1:91" 2, artikel "1:91" 4]
structure Bestuursopdracht91 where
  /-- De echtgenoot die het bestuur krijgt, "met uitsluiting van" de ander. -/
  aan : Huwelijkspartner
  /-- Over welke goederen (met een nummer), eigen goederen van de ander of goederen van de gemeenschap; `none`: alle, anders "een deel daarvan". -/
  goederen : Option (List Nat) := none
  /-- Lid 1, tweede zin: volgens de nadere regels mag hij de ander bij deze goederen niet vertegenwoordigen. -/
  zonderVertegenwoordiging : List Nat := []
  /-- Lid 2: de beschikking, met haar inschrijving en bekendmaking volgens art. 1:86 lid 2 tot en met 4. -/
  beschikking : Ontheffing86
  deriving DecidableEq, Repr

@[artikel "1:91" 1]
def Bestuursopdracht91.omvat (o : Bestuursopdracht91) (goed : Nat) : Bool := o.goederen.all (·.contains goed)

/-- Wie zich op de opdracht beroept. De beschikking "kan aan derden die van haar bestaan onkundig waren, slechts worden tegengeworpen" na inschrijving (art. 1:86 lid 3): dat beschermt de derde, en hij mag zich er zelf wel op beroepen. -/
@[artikel "1:91" 2, artikel "1:86" 3]
inductive Beroep91 where
  /-- Een echtgenoot tegenover de ander, of de derde zelf. -/
  | nietTegenDerde
  /-- De beschikking wordt aan een derde tegengeworpen; `onkundig`: hij kende haar niet. -/
  | tegenDerde (onkundig : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:91 lid 1 en 2: geldt de opdracht op dag `op` bij dit beroep? Art. 1:86 leden 2 tot en met 4 gelden, maar lid 1 ("in het vervolg") niet: zij werkt dus vanaf de dag van de beschikking. Gekozen lezing: na de
opheffing bestuurt de ander meteen weer, tegenover iedereen. Andere lezing: ook de opheffing werkt tegen wie haar niet kende pas zoals art. 1:86 lid 3 zegt. -/
@[artikel "1:91" 1, artikel "1:91" 2, artikel "1:86" 2, artikel "1:86" 3, artikel "1:86" 4]
def Bestuursopdracht91.werkt (o : Bestuursopdracht91) (beroep : Beroep91) (op : Dag) : Bool :=
  decide (o.beschikking.beschikking ≤ op) && o.beschikking.opgeheven.all (decide <| op < ·) && (beroep != .tegenDerde true || o.beschikking.bekendVoorDerden op)

/-- Art. 1:90 lid 1 en 1:91 lid 1 en 2: wie een eigen goed van `eigenaar` bestuurt op dag `op`: hijzelf, tenzij de rechtbank het bestuur "met uitsluiting van" hem aan de ander heeft opgedragen. Aan een derde die van de
beschikking niets wist, kan zij pas worden tegengeworpen zoals bij art. 1:86 (`beroep`). Goederen van de gemeenschap staan bij `Gemeenschapsgoed97.bestuur`. -/
@[artikel "1:90" 1, artikel "1:91" 1, artikel "1:91" 2, artikel "1:86" 2, artikel "1:86" 3, artikel "1:86" 4]
def art1_90_bestuurder (eigenaar : Huwelijkspartner) (opdracht : Option Bestuursopdracht91) (goed : Nat) (beroep : Beroep91) (op : Dag) : Huwelijkspartner :=
  match opdracht.filter fun o => o.omvat goed && o.werkt beroep op with
  | some o => o.aan
  | none => eigenaar

/-- Art. 1:90 lid 1 en 1:91 lid 1 en 2: kan de derde die met deze echtgenoot over een eigen goed van `eigenaar` handelde, hem voor bevoegd houden? Wie met de aangewezen echtgenoot handelde, beroept zich zelf op de beschikking. Handelde hij met de ander, dan moet
zij hem worden tegengeworpen, en dat kan niet altijd als hij haar niet kende. -/
@[artikel "1:90" 1, artikel "1:91" 1, artikel "1:91" 2, artikel "1:86" 3]
def art1_90_bevoegd (eigenaar : Huwelijkspartner) (opdracht : Option Bestuursopdracht91) (goed : Nat) (handelt : Huwelijkspartner) (derdeOnkundig : Bool) (op : Dag) : Bool :=
  [Beroep91.nietTegenDerde, .tegenDerde derdeOnkundig].any fun b => art1_90_bestuurder eigenaar opdracht goed b op == handelt

/-- **Na de beschikking kan de eigenaar zijn huis niet meer zelf besturen, maar wie het van hem koopt en van niets weet, is beschermd zolang zij niet is ingeschreven.** Koopt hij het van de ander, die
het bestuur kreeg, dan is die bevoegd, of de koper de beschikking nu kende of niet. Goederen buiten de opdracht bestuurt hij gewoon
zelf, en na de opheffing alles weer. Wie het bestuur krijgt, houdt ook dat over zijn eigen goederen. -/
theorem art1_91_uitsluiting (e : Huwelijkspartner) (b op : Dag) (h : b ≤ op) (g : Nat) (gs : List Nat) (n : g ∉ gs) :
    let o : Bestuursopdracht91 := { aan := e.ander, beschikking := { beschikking := b, ingeschreven := none } }
    art1_90_bestuurder e (some o) g .nietTegenDerde op = e.ander ∧ art1_90_bestuurder e (some o) g (.tegenDerde false) op = e.ander ∧ art1_90_bestuurder e (some o) g (.tegenDerde true) op = e ∧
      (∀ k, art1_90_bevoegd e (some o) g e.ander k op = true) ∧ art1_90_bevoegd e (some o) g e true op = true ∧ art1_90_bevoegd e (some o) g e false op = false ∧
      art1_90_bestuurder e (some { o with goederen := some gs }) g .nietTegenDerde op = e ∧
      art1_90_bestuurder e none g .nietTegenDerde op = e ∧ art1_90_bestuurder e.ander (some o) g .nietTegenDerde op = e.ander ∧
      art1_90_bestuurder e (some { o with beschikking := { o.beschikking with opgeheven := some op } }) g .nietTegenDerde op = e := by
  cases e <;> simp [art1_90_bevoegd, Huwelijkspartner.ander, art1_90_bestuurder, Bestuursopdracht91.omvat, Bestuursopdracht91.werkt, Ontheffing86.bekendVoorDerden, Option.filter, h, n]

/-- Art. 1:91 lid 4: kan de aangewezen echtgenoot de ander vertegenwoordigen? "bij andere dan bestuurshandelingen met betrekking tot die goederen": goederen waarvan het bestuur aan de ander "wordt onttrokken", dus die hij zonder de opdracht alleen of mede bestuurde
(`bestuurders`), behalve waar de nadere regels van lid 1 anders zeggen. Bestuurshandelingen
verricht hij als bestuurder zelf. Alleen zolang de opdracht geldt (`Bestuursopdracht91.werkt`). -/
@[artikel "1:91" 1, artikel "1:91" 4]
def Bestuursopdracht91.vertegenwoordigt (o : Bestuursopdracht91) (goed : Nat) (bestuurders : List Huwelijkspartner) (bestuurshandeling : Bool) (beroep : Beroep91) (op : Dag) : Bool :=
  o.werkt beroep op && o.omvat goed && bestuurders.contains o.aan.ander && !bestuurshandeling && !o.zonderVertegenwoordiging.contains goed

/-- **De vertegenwoordiging gaat niet verder dan de goederen van de opdracht, en de rechter kan haar inperken.** Zij begint bij de beschikking en houdt op bij de opheffing: van dag 1 tot dag 5, niet op dag 0 of dag 5. Voor
goederen die de aangewezene toch al alleen bestuurde, zoals zijn eigen goederen, geldt zij niet. Een derde kan zich ook zonder inschrijving op haar beroepen. -/
theorem art1_91_lid4_alleenDieGoederen (o : Bestuursopdracht91) (g : Nat) (l : List Huwelijkspartner) (k : Beroep91) (op : Dag) :
    (o.vertegenwoordigt g l false k op = true → o.omvat g = true ∧ g ∉ o.zonderVertegenwoordiging ∧ o.aan.ander ∈ l) ∧ o.vertegenwoordigt g l true k op = false ∧ o.vertegenwoordigt g [o.aan] false k op = false ∧
      { o with goederen := none, zonderVertegenwoordiging := [] }.vertegenwoordigt g [o.aan.ander] false k op = o.werkt k op ∧
      [0, 1, 4, 5].map (({ aan := .tweede, beschikking := { beschikking := 1, opgeheven := some 5, ingeschreven := none } } : Bestuursopdracht91).vertegenwoordigt g [.eerste] false .nietTegenDerde) = [false, true, true, false] := by
  have a : (o.aan.ander == o.aan) = false := by cases o.aan <;> rfl
  refine ⟨?_, by simp [Bestuursopdracht91.vertegenwoordigt], by simp [Bestuursopdracht91.vertegenwoordigt, beq_eq_false_iff_ne.1 a], by simp [Bestuursopdracht91.vertegenwoordigt, Bestuursopdracht91.omvat, Bestuursopdracht91.werkt], by simp [Bestuursopdracht91.vertegenwoordigt, Bestuursopdracht91.omvat, Bestuursopdracht91.werkt, Huwelijkspartner.ander]⟩
  simp +contextual [Bestuursopdracht91.vertegenwoordigt]

/-- Een verplichting of recht uit de handeling waartoe een echtgenoot toetreedt. -/
@[artikel "1:90" 4]
inductive Toetredingspost where
  | gewoon
  | bijkomstig
  /-- "reeds opeisbare rechten en verplichtingen" -/
  | reedsOpeisbaar
  deriving DecidableEq, Repr

/-- De toetreding tot een handeling van de andere echtgenoot (art. 1:90 lid 4). -/
@[artikel "1:90" 4]
structure Toetreding90 where
  /-- Hij bestuurt het goed waarover de handeling gaat. -/
  bestuurtGoed : Bool := true
  /-- De handeling die de ander verrichtte, met of zonder wederpartij. -/
  zijdigheid : Zijdigheid := .meerzijdig
  /-- Tot wie de verklaring is gericht. -/
  gerichtTot : List MedePartij := [.partijen]
  wetEistVorm : Bool := false
  inDieVorm : Bool := false
  /-- Wat hij van de toetreding uitsluit. -/
  uitgesloten : List Toetredingspost := []
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 1:90 lid 4, eerste tot en met derde zin: is de toetreding geldig? De verklaring gaat naar hen die partij zijn, en volgens art. 3:56 mede naar wie bij een eenzijdige handeling als partij geldt; is een vorm voorgeschreven,
dan geldt die ook voor de toetreding. -/
@[artikel "1:90" 4]
def Toetreding90.geldig (t : Toetreding90) : Bool :=
  t.bestuurtGoed && t.gerichtTot.contains .partijen && t.gerichtTot.contains t.zijdigheid.medePartij && (!t.wetEistVorm || t.inDieVorm)

/-- Art. 1:90 lid 4, laatste zin: is hij aan deze post gebonden? Alleen "bijkomstige" en "reeds opeisbare" kan hij uitsluiten. -/
@[artikel "1:90" 4]
def Toetreding90.gebonden (t : Toetreding90) (p : Toetredingspost) : Bool := t.geldig && (p == .gewoon || !t.uitgesloten.contains p)

/-- Art. 1:90 lid 4, slot: hij verbindt zich "onder eerbiediging van tevoren aan derden verleende rechten": gaat het recht van een derde, verleend op `verleend`, voor? -/
@[artikel "1:90" 4]
def Toetreding90.eerbiedigt (t : Toetreding90) (verleend : Dag) : Bool := decide (verleend < t.op)

/-- **Verkoopt de een het huis dat de ander bestuurt, dan kan die alsnog meedoen, maar niet half**: de hoofdverplichting kan hij niet uitsluiten, een al opeisbare boete wel. Zonder de voorgeschreven vorm gaat het niet, en een
huurder aan wie hij het huis eerder verhuurde, houdt zijn recht. -/
theorem art1_90_lid4_toetreden (t : Toetreding90) (h : t.geldig = true) (d : Dag) :
    t.gebonden .gewoon = true ∧ { t with uitgesloten := [.reedsOpeisbaar] }.gebonden .reedsOpeisbaar = false ∧ { t with wetEistVorm := true, inDieVorm := false }.geldig = false ∧
      { t with zijdigheid := .eenzijdigGericht, gerichtTot := [.partijen] }.geldig = false ∧ { t with bestuurtGoed := false }.geldig = false ∧ (t.eerbiedigt d = true ↔ d < t.op) ∧
      ({ op := d } : Toetreding90).geldig = true := by
  refine ⟨by simp [Toetreding90.gebonden, h], by simp [Toetreding90.gebonden], by simp [Toetreding90.geldig], ?_, by simp [Toetreding90.geldig], by simp [Toetreding90.eerbiedigt], rfl⟩
  simp [Toetreding90.geldig, Zijdigheid.medePartij]

/-- Art. 1:92 lid 1: een derde die niet kan weten wie bestuurt, mag afgaan op wie de roerende zaak of het toonderpapier heeft. -/
@[artikel "1:92" 1]
def art1_92_magBevoegdAchten (roerendGeenRegistergoedOfToonder kenbaarWieBestuurt heeftOnderZich : Bool) : Bool :=
  roerendGeenRegistergoedOfToonder && !kenbaarWieBestuurt && heeftOnderZich

/-- **Een koper mag afgaan op wie de fiets bij zich heeft, tenzij hij kan weten dat de ander erover gaat.** Bij een huis of een ander registergoed helpt dat niet. -/
theorem art1_92_lid1_fiets (k h : Bool) : (art1_92_magBevoegdAchten true k h = true ↔ k = false ∧ h = true) ∧ art1_92_magBevoegdAchten false k h = false := by cases k <;> cases h <;> decide

/-- Een echtgenoot die door een handeling van de ander in zijn bestuur is gestoord door een derde (art. 1:92 lid 2). -/
@[artikel "1:92" 2]
structure Bestuursstoornis92 where
  derdeTeGoederTrouw : Bool := true
  /-- De dag waarop de stoornis "te zijner kennis is gekomen". -/
  bekend : Option Dag := none
  /-- Hoeveel dagen hier een redelijke termijn zijn. -/
  redelijk : Nat
  verzet : Option Dag := none
  /-- De laatste dag van een redelijke termijn die de derde hem stelde om de stoornis te beëindigen. -/
  gesteldTot : Option Dag := none
  /-- De dag waarop hij die bevoegdheid gebruikte. -/
  gebruikt : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:92 lid 2: kan hij de stoornis op dag `op` nog beëindigen? Tegenover een derde te goeder trouw niet meer als hij zich niet binnen een redelijke termijn na zijn kennis heeft verzet, en ook niet als hij een termijn die de
derde stelde, liet lopen. Een derde die niet te goeder trouw is, beschermt het lid niet. -/
@[artikel "1:92" 2]
def Bestuursstoornis92.kanBeeindigen (s : Bestuursstoornis92) (op : Dag) : Bool :=
  let opTijd (uiterlijk : Dag) (gedaan : Option Dag) := gedaan.any (decide <| · ≤ uiterlijk) || decide (op ≤ uiterlijk)
  !s.derdeTeGoederTrouw || (s.bekend.all (fun b => opTijd (b + s.redelijk) s.verzet) && s.gesteldTot.all (opTijd · s.gebruikt))

/-- **Wie nog niet weet dat zijn auto is verkocht, verliest niets, en tegen een koper te kwader trouw helpt afwachten hem ook niet de das om.** Wie het weet en stilzit tot na de redelijke termijn, is zijn recht kwijt. -/
theorem art1_92_lid2_kennisEnTrouw (b r op : Dag) (h : b + r < op) :
    ({ redelijk := r } : Bestuursstoornis92).kanBeeindigen op = true ∧ ({ redelijk := r, bekend := some b } : Bestuursstoornis92).kanBeeindigen op = false ∧
      ({ redelijk := r, bekend := some b, derdeTeGoederTrouw := false } : Bestuursstoornis92).kanBeeindigen op = true ∧ ({ redelijk := r, bekend := some b, verzet := some b } : Bestuursstoornis92).kanBeeindigen op = true ∧
      ({ redelijk := r, bekend := some b, verzet := some b, gesteldTot := some (b + r) } : Bestuursstoornis92).kanBeeindigen op = false := by
  have h' : ¬ op ≤ b + r := Nat.not_le.2 h
  simp [Bestuursstoornis92.kanBeeindigen, h']

/-- Tussen wie vermogen is verschoven (art. 1:92 lid 3). -/
@[artikel "1:92" 3]
inductive Vermogensverschuiving where
  | tussenEchtgenoten
  /-- "tussen een der echtgenoten en een tussen hen bestaande gemeenschap" -/
  | echtgenootEnGemeenschap
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:92 lid 3: kan men tegen een derde aanvoeren dat een vordering tot vergoeding niet opeisbaar is? Niet als zij "tijdens het huwelijk is ontstaan wegens vermogensverschuiving tussen de echtgenoten onderling" of met hun
gemeenschap. -/
@[artikel "1:92" 3]
def art1_92_lid3_tegenwerpen (v : Vermogensverschuiving) (tijdensHuwelijkOntstaan : Bool) : Bool := v == .andere || !tijdensHuwelijkOntstaan

/-- **Een schuldeiser die beslag legt op de vergoeding van art. 1:87, hoeft niet te horen dat die pas later te betalen is**; dat geldt niet voor een vordering van voor het huwelijk. -/
theorem art1_92_lid3_derde (p : Huwelijkspartner) (v : Vermogensverschuiving) :
    (art1_87_schuldenaar p p.ander .verkrijging).isSome = true ∧ (art1_92_lid3_tegenwerpen v true = true ↔ v = .andere) ∧ art1_92_lid3_tegenwerpen v false = true := by
  cases p <;> cases v <;> decide

end Wetgeving.BurgerlijkWetboek
