import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemeVordering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling

/-!
# Burgerlijk Wetboek Boek 4, titel 6, afdeling 1: gevolgen van de erfopvolging (art. 4:116 en 4:182–4:189)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Wat erfgenamen op de sterfdag krijgen, wanneer zij met eigen geld voor de schulden instaan, en waar anderen op mogen afgaan: het
boedelregister en de verklaring van erfrecht.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wat overgaat (art. 4:116, 4:182 en 4:183) -/

/-- Iets uit het leven van de erflater (art. 4:182). -/
@[artikel "4:182" 1, artikel "4:182" 2]
inductive Nagelatenpositie where
  /-- Een recht; `overgankelijk`: vatbaar voor overgang, anders dan bijvoorbeeld een vruchtgebruik. -/
  | recht (overgankelijk : Bool)
  | bezitOfHouderschap
  /-- Een schuld; `eindigtDoorDood`: bijvoorbeeld een persoonlijke werkverplichting. -/
  | schuld (eindigtDoorDood : Bool)
  deriving DecidableEq, Repr

/-- Wie de positie van rechtswege krijgt. -/
@[artikel "4:182" 1, artikel "4:182" 2]
inductive Goederenopvolger where
  | erfgenamen
  | echtgenoot
  | niemand
  deriving DecidableEq, Repr

/-- Art. 4:182: wie opvolgt op het ogenblik van overlijden. Bij de wettelijke verdeling krijgt de echtgenoot de goederen (art. 4:13 lid 2), het bezit en het houderschap; schuldenaar worden ook dan alle erfgenamen (lid 2). -/
@[artikel "4:182" 1, artikel "4:182" 2]
def Nagelatenpositie.opvolger (p : Nagelatenpositie) (verdeeldNaar13 : Bool) : Goederenopvolger := match p with
  | .recht overgankelijk => if !overgankelijk then .niemand else if verdeeldNaar13 then .echtgenoot else .erfgenamen
  | .bezitOfHouderschap => if verdeeldNaar13 then .echtgenoot else .erfgenamen
  | .schuld eindigt => if eindigt then .niemand else .erfgenamen

/-- **Erven gaat zonder handtekening of levering, met de schulden erbij.** Bij een wettelijke verdeling krijgt moeder alle goederen, maar worden ook de kinderen schuldenaar; hun eigen spullen zijn wel veilig (art. 4:14 lid 3). -/
theorem art4_182_saisine : (Nagelatenpositie.recht true).opvolger false = .erfgenamen ∧ (Nagelatenpositie.recht true).opvolger true = .echtgenoot ∧ (Nagelatenpositie.schuld false).opvolger true = .erfgenamen ∧
    art4_14_uitwinbaarBijKind 5000 0 false = 0 ∧ (Nagelatenpositie.recht false).opvolger false = .niemand := by decide

/-- Art. 4:182 lid 2: waarvoor elke erfgenaam is verbonden: bij een deelbare prestatie zijn erfdeel, tenzij zij hoofdelijk verbonden zijn; bij een ondeelbare, zoals een verkocht schilderij leveren, ieder voor het geheel (art. 6:6 lid 2). Bij de wettelijke verdeling moet de echtgenoot daarnaast alles voldoen
(art. 4:14 lid 1). -/
@[artikel "4:182" 2]
def art4_182_verbondenVoor (schuld : Nat) (erfdelen : List Nat) (hoofdelijk : Bool) (deelbaar : Bool := true) : List Nat := if hoofdelijk || !deelbaar then erfdelen.map fun _ => schuld else evenredig schuld erfdelen

/-- **De bank kan bij een van drie kinderen maar een derde van vaders lening opeisen**, tenzij zij hoofdelijk verbonden zijn. Verkocht vader een schilderij, dan moet elk kind het in zijn geheel leveren. -/
theorem art4_182_derde (s : Nat) (e : List Nat) : (art4_182_verbondenVoor s e false).sum ≤ s ∧ art4_182_verbondenVoor 9000 [1, 1, 1] false = [3000, 3000, 3000] ∧ art4_182_verbondenVoor 9000 [1, 1, 1] true = [9000, 9000, 9000] ∧
    art4_182_verbondenVoor 9000 [1, 1, 1] false false = [9000, 9000, 9000] :=
  ⟨evenredig_nietMeer _ _, by decide, by decide, by decide⟩

/-- Art. 4:116: heeft een erfgenaam uit een testament dezelfde rechten en plichten als een bij versterf? Beiden zijn erfgenaam; de grond maakt geen verschil. -/
@[artikel "4:116"]
def Erfrechtsgrond.isErfgenaam : Erfrechtsgrond → Bool := fun _ => true

/-- Een goed dat een ander onder zich heeft (art. 4:183). -/
@[artikel "4:183"]
inductive Opgevorderdgoed where
  | vanNalatenschap
  /-- De erflater hield het bij zijn overlijden voor een derde, zoals een geleende fiets. -/
  | doorErflaterVoorDerdeGehouden
  /-- Het had met de erflater niets te maken. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:183: wie goederen opvordert van iemand die ze zonder recht houdt, ook goederen die de erflater voor anderen hield. Bij de wettelijke verdeling alleen de echtgenoot. -/
@[artikel "4:183"]
def art4_183_magOpvorderen (g : Option Erfrechtsgrond) (isEchtgenoot verdeeldNaar13 houderHeeftRecht : Bool) (goed : Opgevorderdgoed := .vanNalatenschap) : Bool :=
  goed != .ander && !houderHeeftRecht && if verdeeldNaar13 then isEchtgenoot else g.any (·.isErfgenaam)

/-- **Een vriend die tot erfgenaam is benoemd, kan de auto bij de buurman ophalen net als een zoon**, ook als vader hem zelf maar te leen had; bij een wettelijke verdeling kan alleen moeder dat. -/
theorem art4_183_auto (g : Erfrechtsgrond) (o : Option Erfrechtsgrond) (e v h : Bool) : art4_183_magOpvorderen (some g) false false false = true ∧ art4_183_magOpvorderen (some .versterf) false true false = false ∧ art4_183_magOpvorderen (some .versterf) true true false = true ∧
    art4_183_magOpvorderen none false false false = false ∧ art4_183_magOpvorderen (some g) false false true = false ∧ art4_183_magOpvorderen (some g) false false false .doorErflaterVoorDerdeGehouden = true ∧ art4_183_magOpvorderen o e v h .ander = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Met eigen geld aansprakelijk (art. 4:184) -/

/-- Hoe een erfgenaam heeft gekozen (art. 4:190 lid 1). -/
@[artikel "4:190" 1]
inductive Erfkeuze where
  | zuiver
  /-- Onder voorrecht van boedelbeschrijving. -/
  | beneficiair
  | verworpen
  deriving DecidableEq, Repr

/-- Wat een erfgenaam deed (art. 4:184 lid 2). -/
@[artikel "4:184" 2]
structure Erfgenaamgedrag where
  /-- `none`: nog geen keuze. -/
  keuze : Option Erfkeuze
  /-- Onder b: verhinderde de voldoening, en dat is hem te verwijten. -/
  verhinderdVerwijtbaar : Bool := false
  /-- Onder c: maakte opzettelijk goederen zoek, verborg ze of onttrok ze aan het verhaal. -/
  goederenOnttrokken : Bool := false
  /-- Onder d: schoot als vereffenaar in ernstige mate verwijtbaar tekort. -/
  vereffenaarErnstigTekort : Bool := false
  /-- Onder a: de schuld rust niet op hem, of hij is er geheel van ontheven (art. 4:194a lid 2). Is hij voor een deel ontheven, dan `art4_184_uitEigenVermogen`. -/
  ontheven : Bool := false
  /-- Onder a met art. 4:14 lid 3: hij is een kind bij de wettelijke verdeling; dan beschermt dat lid zijn goederen, ook na zuivere aanvaarding (`Verhaalsobjectkind.uitwinbaar` zegt tot hoever). -/
  kindBijWettelijkeVerdeling : Bool := false
  /-- Onder a met art. 4:87 lid 5: het gaat om de uitgestelde schuld aan een legitimaris die ten laste komt van zijn erfdeel als echtgenoot of levensgezel. -/
  uitstelLegitieme : Uitstelgrond := .geen
  deriving DecidableEq, Repr

/-- Art. 4:184 lid 2 en 4: moet hij deze schuld ten laste van zijn overige vermogen voldoen? Gronden b en c blijven ook na verwerping gelden; het gaat om gedrag van vóór die verwerping. Leeskeuze: art. 4:14 lid 3 beschermt een kind niet op de gronden b, c en d; alleen onder a staat "onverminderd". Voor een last geldt hetzelfde als hij onder lid 5 valt (`Lastuitgave.volgtLid2`). -/
@[artikel "4:184" 2, artikel "4:184" 4, artikel "4:14" 3, artikel "4:87" 5]
def Erfgenaamgedrag.metEigenVermogen (e : Erfgenaamgedrag) : Bool :=
  (e.keuze == some .zuiver && !e.ontheven && !e.kindBijWettelijkeVerdeling) || (e.keuze.any (· != .verworpen) && art4_87_geheelVermogen e.uitstelLegitieme false) ||
    e.verhinderdVerwijtbaar || e.goederenOnttrokken || (e.vereffenaarErnstigTekort && e.keuze != some .verworpen)

/-- **Een kind dat bij de wettelijke verdeling zuiver aanvaardt, staat niet met zijn spaargeld voor vaders schulden in; een weduwe die beneficiair aanvaardt wel voor de uitgestelde legitieme.** -/
theorem art4_184_onverminderd : ({ keuze := some .zuiver, kindBijWettelijkeVerdeling := true } : Erfgenaamgedrag).metEigenVermogen = false ∧ ({ keuze := some .beneficiair, uitstelLegitieme := .wettelijkeVerdeling } : Erfgenaamgedrag).metEigenVermogen = true ∧
    ({ keuze := some .beneficiair, uitstelLegitieme := .vruchtgebruik } : Erfgenaamgedrag).metEigenVermogen = false ∧ ({ keuze := some .zuiver, kindBijWettelijkeVerdeling := true, goederenOnttrokken := true } : Erfgenaamgedrag).metEigenVermogen = true ∧
    ({ keuze := some .verworpen, uitstelLegitieme := .voorwaarde82 } : Erfgenaamgedrag).metEigenVermogen = false := by decide

/-- Art. 4:184 lid 2 onder a met art. 4:194a lid 2: hoeveel van het deel waarvoor hij verbonden is, hij uit eigen vermogen moet voldoen. `ontheffing`: het bedrag waarvan de kantonrechter hem onthief ("geheel of gedeeltelijk"); dat helpt niet wie op grond van b, c of d aansprakelijk is. -/
@[artikel "4:184" 2, artikel "4:194a" 2]
def art4_184_uitEigenVermogen (verbondenVoor ontheffing : Nat) (e : Erfgenaamgedrag) : Nat :=
  if !e.metEigenVermogen then 0 else if { e with keuze := some .beneficiair }.metEigenVermogen then verbondenVoor else verbondenVoor - ontheffing

/-- Wie van € 30.000 van een schuld van € 50.000 is ontheven, betaalt nog € 20.000; wie spullen wegmaakte, alles. -/
theorem art4_184_deelsOntheven : art4_184_uitEigenVermogen 50000 30000 { keuze := some .zuiver } = 20000 ∧ art4_184_uitEigenVermogen 50000 30000 { keuze := some .zuiver, goederenOnttrokken := true } = 50000 ∧ art4_184_uitEigenVermogen 50000 0 { keuze := some .beneficiair } = 0 := by decide

/-- Waaruit een last bestaat (art. 4:184 lid 5). -/
@[artikel "4:184" 5]
inductive Lastuitgave where
  | geld
  | goedBuitenNalatenschap
  | goedUitNalatenschap
  /-- Bijvoorbeeld de kat verzorgen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:184 lid 5: geldt lid 2 ook voor deze last? Bij een uitgave van geld, of van een goed dat niet tot de nalatenschap behoort. -/
@[artikel "4:184" 5]
def Lastuitgave.volgtLid2 : Lastuitgave → Bool
  | .geld | .goedBuitenNalatenschap => true
  | .goedUitNalatenschap | .anders => false

/-- Moet hij van vader een piano voor de kerk kopen, dan hoeft hij dat na beneficiaire aanvaarding niet uit eigen zak te doen; de eigen piano van vader afgeven is iets anders. -/
theorem art4_184_lid5_piano : Lastuitgave.goedBuitenNalatenschap.volgtLid2 = true ∧ Lastuitgave.goedUitNalatenschap.volgtLid2 = false ∧ Lastuitgave.geld.volgtLid2 = true := by decide

/-- **Wie eerst de juwelen wegstopt en daarna verwerpt, betaalt vaders schulden toch.** Wie beneficiair aanvaardt en netjes handelt, verliest hoogstens wat hij uit de nalatenschap kreeg (`art4_184_uitgekeerd`). -/
theorem art4_184_juwelen : ({ keuze := some .verworpen, goederenOnttrokken := true } : Erfgenaamgedrag).metEigenVermogen = true ∧ ({ keuze := some .verworpen } : Erfgenaamgedrag).metEigenVermogen = false ∧
    ({ keuze := some .beneficiair } : Erfgenaamgedrag).metEigenVermogen = false ∧ ({ keuze := some .zuiver } : Erfgenaamgedrag).metEigenVermogen = true ∧ ({ keuze := some .zuiver, ontheven := true } : Erfgenaamgedrag).metEigenVermogen = false := by decide

/-- Een erfgenaam bij wie een schuldeiser verhaal zoekt (art. 4:184 lid 1–3). -/
@[artikel "4:184" 1, artikel "4:184" 3]
structure Verhaalserfgenaam where
  gedrag : Erfgenaamgedrag
  /-- Waarvoor hij is verbonden (art. 4:182 lid 2). -/
  verbondenVoor : Nat
  /-- Wat hij al uit de nalatenschap kreeg. -/
  uitgekeerd : Nat := 0
  /-- Van welk bedrag de kantonrechter hem onthief (art. 4:194a lid 2), als dat niet de hele schuld is. -/
  ontheffing : Nat := 0
  /-- Van een kind bij de wettelijke verdeling: wat van zijn geldvordering op de echtgenoot nog openstaat (art. 4:13 lid 3). -/
  openGeldvordering : Nat := 0
  /-- Een kind bij de wettelijke verdeling wijst goederen van de echtgenoot aan die voldoende verhaal bieden (art. 4:14 lid 3). -/
  echtgenootBiedtVerhaal : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:184 lid 2 en 3: hoeveel de schuldeiser op het vermogen van deze erfgenaam kan verhalen:
- met zijn hele vermogen aansprakelijk: het deel waarvoor hij is verbonden, min een ontheffing (art. 4:194a lid 2), maar altijd wat hij krachtens erfrecht verkreeg;
- een kind bij de wettelijke verdeling: wat er van zijn geldvordering nog openstaat (`Verhaalsobjectkind.uitwinbaar`), en van zijn andere goederen hoogstens wat het al op die vordering kreeg, maar dat laatste niet als het goederen van de echtgenoot aanwijst (art. 4:14 lid 3);
- beneficiair of geheel ontheven: hoogstens wat hij uit de nalatenschap verkreeg. Tijdens de vereffening kan dat bij beneficiaire aanvaarding alleen als het ook in een faillissement kon (lid 3, tweede zin, met art. 4:223 lid 1); leeskeuze: dat geldt ook voor een kind bij de wettelijke verdeling.
Leeskeuze: ook bij lid 3 gaat het niet verder dan het deel waarvoor hij is verbonden (art. 4:182 lid 2). -/
@[artikel "4:184" 2, artikel "4:184" 3, artikel "4:14" 3, artikel "4:194a" 2]
def Verhaalserfgenaam.verhaal (v : Verhaalserfgenaam) (vereffeningLoopt separatist : Bool) : Nat :=
  let ontvangen := min v.verbondenVoor v.uitgekeerd
  if v.gedrag.metEigenVermogen then max ontvangen (art4_184_uitEigenVermogen v.verbondenVoor v.ontheffing v.gedrag)
  else if v.gedrag.keuze == some .verworpen || v.gedrag.keuze.isNone || (v.gedrag.keuze == some .beneficiair && vereffeningLoopt && !separatist) then 0
  else if v.gedrag.kindBijWettelijkeVerdeling then min v.verbondenVoor ((Verhaalsobjectkind.geldvordering v.openGeldvordering).uitwinbaar v.verbondenVoor v.uitgekeerd v.echtgenootBiedtVerhaal + Verhaalsobjectkind.eigenGoederen.uitwinbaar v.verbondenVoor v.uitgekeerd v.echtgenootBiedtVerhaal)
  else ontvangen

/-- Art. 4:184 lid 1–3: hoeveel een schuldeiser in totaal kan halen: uit de nalatenschap en van de erfgenamen. Ook op de nalatenschap zelf kan hij tijdens de vereffening alleen uitwinnen als hij het in een faillissement kon (art. 4:223 lid 1). -/
@[artikel "4:184" 1, artikel "4:184" 2, artikel "4:184" 3]
def art4_184_verhaal (schuld goederenNalatenschap : Nat) (erfgenamen : List Verhaalserfgenaam) (vereffeningLoopt : Bool := false) (separatist : Bool := false) : Nat :=
  min schuld ((if vereffeningLoopt && !separatist then 0 else goederenNalatenschap) + (erfgenamen.map (·.verhaal vereffeningLoopt separatist)).sum)

/-- **Beneficiair aanvaarden beschermt je geld, niet wat je al uit de erfenis kreeg.** Aanvaardt van twee kinderen er één zuiver en de ander beneficiair, dan staat de eerste maar voor de helft van de schuld in. Tijdens de vereffening moet ook de schuldeiser wachten, behalve bijvoorbeeld de bank met een hypotheek. -/
theorem art4_184_uitgekeerd : let e (k : Erfkeuze) (u : Nat) : Verhaalserfgenaam := { gedrag := { keuze := some k }, verbondenVoor := 25000, uitgekeerd := u }
    art4_184_verhaal 50000 10000 [e .beneficiair 15000] = 25000 ∧ art4_184_verhaal 50000 10000 [e .zuiver 0, e .beneficiair 0] = 35000 ∧ art4_184_verhaal 50000 10000 [e .zuiver 0, e .zuiver 0] = 50000 ∧
    art4_184_verhaal 50000 10000 [e .beneficiair 15000] true = 0 ∧ art4_184_verhaal 50000 10000 [e .beneficiair 15000] true true = 25000 ∧ art4_184_verhaal 50000 10000 [e .beneficiair 40000] = 35000 := by decide

/-- Art. 4:14 lid 4, "onverminderd artikel 184 lid 2": hoeveel de echtgenoot van een tekort uit eigen vermogen moet bijleggen. Onderling draagt zij alle schulden, maar buiten de gevallen van art. 4:184 lid 2 blijft haar eigen vermogen buiten schot. -/
@[artikel "4:14" 4, artikel "4:184" 2]
def art4_14_lid4_uitEigenVermogen (schulden baten : Nat) (echtgenoot : Erfgenaamgedrag) : Nat := if echtgenoot.metEigenVermogen then (art4_14_draagplicht schulden).1 - baten else 0

/-- **Laat vader meer schulden dan bezit na, dan legt moeder bij als zij zuiver aanvaardde, of beneficiair aanvaardde maar spullen wegmaakte** (of een andere grond van art. 4:184 lid 2 geldt). De kinderen dragen onderling hoe dan ook niets. -/
theorem art4_14_lid4_tekort : art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .beneficiair } = 0 ∧ art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .beneficiair, goederenOnttrokken := true } = 20000 ∧ art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .zuiver } = 20000 ∧ (art4_14_draagplicht 50000).2 = 0 := by decide

/-! ## De eerste drie maanden (art. 4:185) -/

/-- Een verlenging van de drie maanden tegenover bepaalde schuldeisers (art. 4:185 lid 3). -/
@[artikel "4:185" 3]
structure Rustverlenging where
  verleendOp : Dag
  tot : Dag
  bijzondereOmstandigheden : Bool := true
  /-- Zij geldt voor deze schuldeiser. -/
  tegenDezeSchuldeiser : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:185 lid 1 en 3: de laatste dag van de rust. Verlengen kan alleen voordat de lopende termijn afloopt; elke verlenging telt vanaf de vorige. -/
@[artikel "4:185" 1, artikel "4:185" 3]
def art4_185_rustTot (overleden : Dag) (verlengingen : List Rustverlenging) : Option Dag :=
  (AlgemeneTermijnenwet.einddag overleden (.maanden 3)).map fun e => verlengingen.foldl (fun t v => if v.bijzondereOmstandigheden && v.tegenDezeSchuldeiser && v.verleendOp ≤ t then max t v.tot else t) e

/-- Art. 4:185 lid 1: hebben alle erfgenamen zuiver aanvaard? Wie verwierp, is geen erfgenaam meer (art. 4:190 lid 4); is er niemand over of bekend, dan is er ook niet zuiver aanvaard. -/
@[artikel "4:185" 1]
def allenZuiver (keuzes : List (Option Erfkeuze)) : Bool :=
  let over := keuzes.filter (· != some .verworpen)
  !over.isEmpty && over.all (· == some .zuiver)

/-- Art. 4:185: kan een schuldeiser nu verhaal nemen op de goederen? Drie maanden lang niet als niet alle erfgenamen zuiver hebben aanvaard, tenzij hij het ook in een faillissement kon (zoals een pand- of hypotheekhouder). -/
@[artikel "4:185" 1, artikel "4:185" 3]
def art4_185_verhaalMogelijk (keuzes : List (Option Erfkeuze)) (separatist : Bool) (overleden op : Dag) (verlengingen : List Rustverlenging := []) : Bool :=
  allenZuiver keuzes || separatist || (art4_185_rustTot overleden verlengingen).any (· < op)

/-- Art. 4:185 lid 2: kan de kantonrechter nu maatregelen voorschrijven? Alleen op verzoek van een belanghebbende, als hij dat in diens belang nodig acht, en "gedurende die tijd": de drie maanden van lid 1, die er niet zijn als allen zuiver hebben aanvaard. -/
@[artikel "4:185" 2]
def art4_185_maatregelen (overleden op : Dag) (verzoekBelanghebbende : Bool) (verlengingen : List Rustverlenging := []) (nodigInDiensBelang : Bool := true) (keuzes : List (Option Erfkeuze) := [none]) : Bool := verzoekBelanghebbende && nodigInDiensBelang && !allenZuiver keuzes && decide (overleden ≤ op) && (art4_185_rustTot overleden verlengingen).any (op ≤ ·)

vereist Faillissementswet art "57" lid 1 voor art4_185_verhaalMogelijk omdat "pand- en hypotheekhouders kunnen hun recht uitoefenen alsof er geen faillissement was"

/-- **Een verlenging moet op tijd komen**: na vier maanden helpt zij niet meer. Zolang de rust duurt, kan de rechter op verzoek van de schuldeiser wel het huis laten verzekeren. -/
theorem art4_185_verlengen : let d := Datum.nr ⟨2026, 1, 13⟩; let v : Rustverlenging := { verleendOp := Datum.nr ⟨2026, 4, 1⟩, tot := Datum.nr ⟨2026, 6, 1⟩ }
    art4_185_rustTot d [v] = some (Datum.nr ⟨2026, 6, 1⟩) ∧ art4_185_rustTot d [{ v with verleendOp := Datum.nr ⟨2026, 5, 1⟩ }] = some (Datum.nr ⟨2026, 4, 13⟩) ∧ art4_185_rustTot d [{ v with tot := Datum.nr ⟨2026, 3, 1⟩ }] = some (Datum.nr ⟨2026, 4, 13⟩) ∧
    art4_185_rustTot d [{ v with bijzondereOmstandigheden := false }] = some (Datum.nr ⟨2026, 4, 13⟩) ∧ art4_185_rustTot d [{ v with tegenDezeSchuldeiser := false }] = some (Datum.nr ⟨2026, 4, 13⟩) ∧
    art4_185_rustTot d [v, { v with verleendOp := Datum.nr ⟨2026, 5, 20⟩, tot := Datum.nr ⟨2026, 7, 1⟩ }] = some (Datum.nr ⟨2026, 7, 1⟩) ∧
    art4_185_maatregelen d (Datum.nr ⟨2026, 4, 13⟩) true = true ∧ art4_185_maatregelen d (Datum.nr ⟨2026, 4, 14⟩) true = false ∧ art4_185_maatregelen d (Datum.nr ⟨2026, 2, 1⟩) false = false := by decide +kernel

/-- **Op de laatste dag van de drie maanden kan de rechter de rust nog verlengen**, en vanaf de sterfdag zelf kan hij het huis laten verzekeren; daarvoor is er nog geen nalatenschap. -/
theorem art4_185_grensdagen : let d := Datum.nr ⟨2026, 1, 13⟩; let v : Rustverlenging := { verleendOp := Datum.nr ⟨2026, 4, 13⟩, tot := Datum.nr ⟨2026, 6, 1⟩ }
    art4_185_rustTot d [v] = some (Datum.nr ⟨2026, 6, 1⟩) ∧ art4_185_rustTot d [{ v with verleendOp := Datum.nr ⟨2026, 4, 14⟩ }] = some (Datum.nr ⟨2026, 4, 13⟩) ∧ art4_185_maatregelen d d true = true ∧ art4_185_maatregelen d (Datum.nr ⟨2026, 1, 12⟩) true = false := by decide +kernel

/-- **Erfgenamen krijgen drie maanden rust om te kiezen**; alleen wie een pand of hypotheek heeft, hoeft niet te wachten, en aanvaarden allen die overblijven zuiver, dan is de rust voorbij. -/
theorem art4_185_rust : let d := Datum.nr ⟨2026, 1, 13⟩
    art4_185_verhaalMogelijk [some .zuiver, none] false d (Datum.nr ⟨2026, 4, 13⟩) = false ∧ art4_185_verhaalMogelijk [some .zuiver, none] false d (Datum.nr ⟨2026, 4, 14⟩) = true ∧
    art4_185_verhaalMogelijk [none] true d d = true ∧ art4_185_verhaalMogelijk [some .zuiver, some .zuiver] false d d = true ∧ art4_185_verhaalMogelijk [some .zuiver, some .verworpen] false d d = true ∧
    art4_185_verhaalMogelijk [] false d d = false ∧ art4_185_verhaalMogelijk [some .verworpen] false d d = false ∧ art4_185_verhaalMogelijk [some .zuiver, some .beneficiair] false d d = false := by decide +kernel

/-! ## Boedelregister en verklaring van erfrecht (art. 4:186–4:189) -/

/-- Feiten die in het boedelregister komen, met het artikel dat het voorschrijft (art. 4:186 lid 1). -/
@[artikel "4:186" 1, artikel "4:186" 2, artikel "4:18" 1, artikel "4:185" 3, artikel "4:191" 1, artikel "4:192" 2, artikel "4:193" 2, artikel "4:197" 1, artikel "4:206" 6, artikel "4:209" 4]
inductive Boedelregisterfeit where
  /-- Art. 4:18. -/
  | ongedaanmakingVerdeling
  /-- Art. 4:185 lid 3. -/
  | verlengingRusttermijn
  /-- Art. 4:186 lid 2 en 4:197. -/
  | betrokkenNotaris
  /-- Art. 4:191. -/
  | keuzeErfgenaam
  /-- Art. 4:193 lid 2: dat een vertegenwoordigde erfgenaam door tijdsverloop beneficiair aanvaardde, als de kantonrechter dat laat aantekenen. -/
  | tijdsverloopVertegenwoordiger
  /-- Art. 4:192 lid 2: een gestelde termijn en haar verlenging. -/
  | keuzetermijn
  /-- Art. 4:206 lid 6: benoeming en einde. -/
  | vereffenaar
  /-- Art. 4:209 lid 4. -/
  | opheffingVereffening
  /-- Bijvoorbeeld wie er in het testament staat. -/
  | inhoudTestament
  deriving DecidableEq, Repr

/-- Art. 4:186 lid 1: staat het in het openbare register? Inrichting, raadpleging en houder regelt een algemene maatregel van bestuur (lid 3 en 4). -/
@[artikel "4:186" 1, artikel "4:186" 2]
def Boedelregisterfeit.ingeschreven : Boedelregisterfeit → Bool
  | .inhoudTestament => false
  | _ => true

vereist BesluitBoedelregister voor Boedelregisterfeit.ingeschreven omdat "inrichting en raadpleging van het boedelregister (art. 4:186 lid 3)"

/-- **Iedereen kan zien of een erfgenaam heeft verworpen, niemand wat er in het testament staat.** -/
theorem art4_186_openbaar : Boedelregisterfeit.keuzeErfgenaam.ingeschreven = true ∧ Boedelregisterfeit.inhoudTestament.ingeschreven = false := by decide

/-- Art. 4:186 lid 1 en 4: wie het register houdt: de griffiers, tenzij een algemene maatregel van bestuur een ander aanwijst. -/
@[artikel "4:186" 1, artikel "4:186" 4]
def boedelregisterhouder (aangewezenBijAmvb : Option String) : String := aangewezenBijAmvb.getD "griffiers van de rechtbanken"

/-- Art. 4:186 lid 4, tweede zin: mogen gegevens zo worden aangeleverd? Schrijft een algemene maatregel van bestuur een wijze voor, dan "uitsluitend" zo. -/
@[artikel "4:186" 4]
def art4_186_aanleveren (voorgeschrevenWijze : Option String) (wijze : String) : Bool := voorgeschrevenWijze.all (· == wijze)

/-- Zonder zo'n aanwijzing geldt lid 1, en zonder voorschrift mag het op elke manier; met een voorschrift alleen zo. -/
theorem art4_186_houder (a w : String) : boedelregisterhouder none = "griffiers van de rechtbanken" ∧ boedelregisterhouder (some a) = a ∧ art4_186_aanleveren none w = true ∧ art4_186_aanleveren (some "digitaal") "op papier" = false ∧ art4_186_aanleveren (some w) w = true := by
  refine ⟨rfl, rfl, rfl, by decide, by simp [art4_186_aanleveren]⟩

/-- Een feit in een verklaring van erfrecht, met wat er volgens art. 4:188 lid 1 bij hoort te staan. -/
@[artikel "4:188" 1]
inductive Erfrechtverklaringsfeit where
  /-- a: wie erfgenaam is; `aanvaardingVermeld`: met vermelding of zij al hebben aanvaard. -/
  | erfgenamen (aanvaardingVermeld : Bool)
  /-- b: het vruchtgebruik van de echtgenoot; `machtigingenVermeld`: of hij mag vervreemden, bezwaren en verteren; `tijdstipVermeld`: of en tot wanneer hij een beroep op art. 4:29 kan doen. -/
  | vruchtgebruikEchtgenoot (machtigingenVermeld tijdstipVermeld : Bool)
  /-- c: de wettelijke verdeling; `tijdstipVermeld`: of en tot wanneer zij ongedaan kan worden gemaakt. -/
  | wettelijkeVerdeling (tijdstipVermeld : Bool)
  /-- d: aan wie het beheer is opgedragen; `bevoegdhedenVermeld`: met hun bevoegdheden. -/
  | beheer (bevoegdhedenVermeld : Bool)
  /-- e: wie executeur, bewindvoerder of vereffenaar is. -/
  | hoedanigheid
  /-- Bijvoorbeeld de legaten. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:188 lid 1 onder a–e: is dit een van de genoemde feiten, met de vermeldingen die erbij horen? -/
@[artikel "4:188" 1]
def Erfrechtverklaringsfeit.volledig : Erfrechtverklaringsfeit → Bool
  | .erfgenamen a => a
  | .vruchtgebruikEchtgenoot m t => m && t
  | .wettelijkeVerdeling t => t
  | .beheer b => b
  | .hoedanigheid => true
  | .ander => false

/-- Art. 4:188: is dit een verklaring van erfrecht? Een notariële akte met een of meer van de genoemde feiten. Lid 2 laat een algemene maatregel van bestuur toe. Op 30 december 2026 noemde de wetstechnische informatie van Boek 4 in het Basiswettenbestand er geen met art. 4:188 als grondslag, en zoeken op titel (erfrecht, erfrechtverklaring, nalatenschap, erfopvolging, boedelnotaris) gaf er ook geen. -/
@[artikel "4:188" 1, artikel "4:188" 2]
def art4_188_isVerklaring (notarieel : Bool) (feiten : List Erfrechtverklaringsfeit) : Bool := notarieel && feiten.any (·.volledig)

/-- Art. 4:188 lid 1 onder b en c: de tijdstippen die de notaris bij de echtgenoot vermeldt: tot wanneer hij woning en inboedel kan vragen, en tot wanneer hij de verdeling ongedaan kan maken. Bij een vermiste tellen beide vanaf de beschikking (art. 4:18 lid 4 en 4:40); `gesteld`: een kortere termijn van een belanghebbende
(art. 4:31 lid 2); `naOntzegging`: art. 4:31 lid 4. -/
@[artikel "4:188" 1]
def art4_188_tijdstippen (overleden : Dag) (beschikkingGewijsde gesteld naOntzegging : Option Dag := none) : Option Dag × Option Dag :=
  ((Verzorgingsrecht.woningEnInboedel.dagen (erfrechtBegin overleden beschikkingGewijsde) gesteld naOntzegging).1,
    ({ overleden := overleden, beschikkingGewijsde := beschikkingGewijsde, verklaring := overleden, ingeschreven := overleden } : Ongedaanmaking).uiterlijk)

/-- **Een verklaring van één feit is genoeg**; een onderhands stuk van de erfgenamen zelf is er geen, en een akte die een beheerder noemt zonder zijn bevoegdheden ook niet. Bij een vermiste schuiven de tijdstippen mee met de beschikking. -/
theorem art4_188_eenFeit : let d := Datum.nr ⟨2026, 1, 13⟩
    art4_188_isVerklaring true [.beheer true] = true ∧ art4_188_isVerklaring true [.beheer false] = false ∧ art4_188_isVerklaring true [.erfgenamen false] = false ∧ art4_188_isVerklaring true [.vruchtgebruikEchtgenoot true false] = false ∧ art4_188_isVerklaring true [.vruchtgebruikEchtgenoot false true] = false ∧
    art4_188_isVerklaring true [.wettelijkeVerdeling false] = false ∧ art4_188_isVerklaring true [.ander] = false ∧ art4_188_isVerklaring true [.ander, .hoedanigheid] = true ∧ art4_188_isVerklaring false [.erfgenamen true] = false ∧
    art4_188_tijdstippen d = (some (Datum.nr ⟨2026, 7, 13⟩), some (Datum.nr ⟨2026, 4, 13⟩)) ∧ art4_188_tijdstippen (Datum.nr ⟨2020, 1, 1⟩) (some d) = (some (Datum.nr ⟨2026, 7, 13⟩), some (Datum.nr ⟨2026, 4, 13⟩)) ∧
    (art4_188_tijdstippen d none (some (Datum.nr ⟨2026, 3, 1⟩))).1 = some (Datum.nr ⟨2026, 3, 1⟩) := by decide +kernel

/-- Hoe iemand op een verklaring van erfrecht afging (art. 4:187). -/
@[artikel "4:187" 1, artikel "4:187" 3]
structure VertrouwenOpVerklaring where
  /-- Een notariële akte (art. 4:188). -/
  notarieel : Bool := true
  vermeldt : List Erfrechtverklaringsfeit := [.erfgenamen true]
  /-- Het feit waarop hij afging; alleen "te dezen aanzien" is hij beschermd. -/
  gingAfOp : Erfrechtverklaringsfeit := .erfgenamen true
  /-- Hij wist dat de inhoud niet klopte. -/
  wist : Bool := false
  /-- Hij wist het door grove nalatigheid niet. -/
  grofNalatig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:187 lid 1 en 3: geldt hij voor dit feit als te goeder trouw? Alleen als het in een echte verklaring van erfrecht staat. -/
@[artikel "4:187" 1, artikel "4:187" 3]
def VertrouwenOpVerklaring.beschermd (v : VertrouwenOpVerklaring) : Bool := art4_188_isVerklaring v.notarieel v.vermeldt && v.vermeldt.contains v.gingAfOp && v.gingAfOp.volledig && !v.wist && !v.grofNalatig

/-- Art. 4:187 lid 2 en 3: bevrijdt de betaling de schuldenaar? Als de ontvanger bevoegd was, of als hij afging op de verklaring. -/
@[artikel "4:187" 2, artikel "4:187" 3]
def VertrouwenOpVerklaring.betalingBevrijdt (v : VertrouwenOpVerklaring) (ontvangerBevoegd : Bool) : Bool := ontvangerBevoegd || v.beschermd

/-- **De bank die op de verklaring van de notaris uitbetaalt, hoeft niet nog eens te betalen als er later een andere erfgenaam opduikt.** Gewone onoplettendheid schaadt niet, anders dan bij art. 3:11, waar al wie het had moeten weten niet te goeder trouw is. Noemt de akte alleen de executeur, dan mag de bank
er niet uit afleiden wie erfgenaam is. -/
theorem art4_187_bank : ({} : VertrouwenOpVerklaring).betalingBevrijdt false = true ∧ ({ grofNalatig := true } : VertrouwenOpVerklaring).betalingBevrijdt false = false ∧ ({ wist := true } : VertrouwenOpVerklaring).beschermd = false ∧ ({ notarieel := false } : VertrouwenOpVerklaring).beschermd = false ∧
    ({ vermeldt := [.hoedanigheid] } : VertrouwenOpVerklaring).beschermd = false ∧ ({ vermeldt := [.ander], gingAfOp := .ander } : VertrouwenOpVerklaring).beschermd = false ∧ ({ wist := true } : VertrouwenOpVerklaring).betalingBevrijdt true = true ∧
    ({ behoordeTeKennen := true } : Wetenschap).teGoederTrouw = false := by decide

/-- De taal van het aanvraagformulier (art. 4:188a). -/
@[artikel "4:188a"]
inductive Formuliertaal where
  | nederlands
  /-- Een andere officiële taal van de EU. -/
  | andereEUTaal (notarisBegrijptHaar : Bool)
  | buitenEU
  deriving DecidableEq, Repr

/-- Art. 4:188a: geeft de notaris een Europese erfrechtverklaring af? Op verzoek. Dat "kan" met het formulier van de verordening; wie het gebruikt, vult het in het Nederlands in of in een andere officiële taal van de EU die de notaris begrijpt. `none`: een verzoek zonder formulier. -/
@[artikel "4:188a"]
def art4_188a_afgeven (verzocht : Bool) (formulier : Option Formuliertaal) : Bool := verzocht && formulier.all fun t => match t with
  | .nederlands => true
  | .andereEUTaal begrijpt => begrijpt
  | .buitenEU => false

vereist Erfrechtverordening art "62" voor art4_188a_afgeven omdat "wat een Europese erfrechtverklaring is"
vereist Erfrechtverordening art "65" lid 2 voor art4_188a_afgeven omdat "het formulier waarmee de verklaring wordt aangevraagd"

/-- Een formulier in het Pools kan alleen bij een notaris die Pools begrijpt; het formulier is niet verplicht. -/
theorem art4_188a_pools (f : Option Formuliertaal) : art4_188a_afgeven true (some (.andereEUTaal false)) = false ∧ art4_188a_afgeven true (some (.andereEUTaal true)) = true ∧ art4_188a_afgeven true (some .nederlands) = true ∧ art4_188a_afgeven true (some .buitenEU) = false ∧
    art4_188a_afgeven true none = true ∧ art4_188a_afgeven false f = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:189: is er niemand die volgens de wet erft? -/
@[artikel "4:189"]
def art4_189_geenWettelijkeErfgenaam (kandidaten : List Erfkandidaat) : Bool := (art4_10_erfgenamen kandidaten).isEmpty

/-- Art. 4:189: welk deel de Staat onder algemene titel krijgt: "voor zover" er geen erfgenamen zijn. `bijTestament`: het deel dat het testament aan erfgenamen nalaat; `totaal`: in dezelfde maat. -/
@[artikel "4:189"]
def art4_189_staatsdeel (totaal bijTestament : Nat) (kandidaten : List Erfkandidaat) : Nat := if art4_189_geenWettelijkeErfgenaam kandidaten then totaal - bijTestament else 0

/-- **Zonder partner, familie tot de overgrootouders en testament gaat alles naar de Staat**; een stiefkind houdt dat niet tegen, en iemand voorbij de zesde graad ook niet. -/
theorem art4_189_stiefkind : let staak (n : Nat) : Erfkandidaat := { band := .overgrootouder, weg := some .bestaatNietMeer, afstammeling := some n }
    art4_189_geenWettelijkeErfgenaam [] = true ∧ art4_189_geenWettelijkeErfgenaam [{ band := .kind, familierechtelijk := false }] = true ∧ art4_189_geenWettelijkeErfgenaam [staak 3] = false ∧ art4_189_geenWettelijkeErfgenaam [staak 4] = true := by decide

/-- **Benoemt iemand zonder familie een vriend tot erfgenaam, dan krijgt de Staat niets; benoemt hij hem voor de helft, dan de andere helft.** Is er een zus, dan krijgt die de rest. -/
theorem art4_189_vriend : art4_189_staatsdeel 100 100 [] = 0 ∧ art4_189_staatsdeel 100 50 [] = 50 ∧ art4_189_staatsdeel 100 0 [] = 100 ∧ art4_189_staatsdeel 100 50 [{ band := .broerOfZus }] = 0 := by decide

/-- **Een kind dat bij de wettelijke verdeling al € 15.000 van moeder kreeg, kan dat bedrag aan vaders schuldeisers kwijtraken**, maar niet als het spullen van moeder aanwijst. Zijn vordering op moeder kunnen zij ook dan uitwinnen. Wie van een onverwachte schuld is ontheven, betaalt nog wel met wat hij erfde. -/
theorem art4_184_kindEnOntheven : let k : Verhaalserfgenaam := { gedrag := { keuze := some .zuiver, kindBijWettelijkeVerdeling := true }, verbondenVoor := 25000, uitgekeerd := 15000 }; let z : Verhaalserfgenaam := { gedrag := { keuze := some .zuiver }, verbondenVoor := 25000, uitgekeerd := 15000 }
    k.verhaal false false = 15000 ∧ { k with echtgenootBiedtVerhaal := true }.verhaal false false = 0 ∧ { k with echtgenootBiedtVerhaal := true, openGeldvordering := 10000 }.verhaal false false = 10000 ∧ { k with uitgekeerd := 0, openGeldvordering := 25000 }.verhaal false false = 25000 ∧ { z with gedrag := { keuze := some .zuiver, ontheven := true } }.verhaal false false = 15000 ∧ { z with ontheffing := 5000 }.verhaal false false = 20000 ∧ { z with ontheffing := 20000 }.verhaal false false = 15000 ∧
    z.verhaal false false = 25000 ∧ { z with gedrag := { keuze := some .verworpen } }.verhaal false false = 0 ∧ ({ keuze := none, uitstelLegitieme := .wettelijkeVerdeling } : Erfgenaamgedrag).metEigenVermogen = false := by decide

/-- Hebben allen zuiver aanvaard, dan is er geen rusttijd en ook geen maatregel. -/
theorem art4_185_geenRust (d op : Dag) (b : Bool) : art4_185_maatregelen d op b [] true [some .zuiver, some .zuiver] = false ∧ art4_185_maatregelen d op b [] false = false := by cases b <;> simp [art4_185_maatregelen, allenZuiver]

/-- Wie verwierp, is geen vereffenaar en staat ook niet in voor een slechte vereffening; wie beneficiair aanvaardde wel. -/
theorem art4_184_slechteVereffenaar : ({ keuze := some .verworpen, vereffenaarErnstigTekort := true } : Erfgenaamgedrag).metEigenVermogen = false ∧ ({ keuze := some .beneficiair, vereffenaarErnstigTekort := true } : Erfgenaamgedrag).metEigenVermogen = true := by decide

end Wetgeving.BurgerlijkWetboek
