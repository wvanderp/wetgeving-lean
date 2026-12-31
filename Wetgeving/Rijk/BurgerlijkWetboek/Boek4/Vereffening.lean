import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Aanvaarding

/-!
# Burgerlijk Wetboek Boek 4, titel 6, afdeling 3: vereffening van de nalatenschap (art. 4:202–4:226)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

De vereffenaar brengt de schulden in kaart, verkoopt zo nodig goederen en betaalt uit in de rangen van art. 4:7 (`Boedel.voldoening`). De
afdeling leunt op de Faillissementswet, die nog niet in Lean staat; die verbanden staan er met `vereist` bij.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wanneer er wordt vereffend (art. 4:202–4:205) -/

/-- De feiten voor de vraag of er volgens de wet moet worden vereffend (art. 4:202). -/
@[artikel "4:202" 1, artikel "4:202" 2, artikel "4:202" 3]
structure Vereffeningsvraag where
  keuzes : List (Option Erfkeuze)
  /-- Lid 1 onder a: een executeur die opeisbare schulden en legaten mag voldoen, toont aan dat de goederen ruimschoots toereikend zijn. -/
  executeurToontRuimschoots : Bool := false
  /-- Lid 1 onder b. -/
  rechtbankBenoemdeVereffenaar : Bool := false
  /-- Lid 2: de kantonrechter onthief op verzoek van een wettelijke vertegenwoordiger; dat kan alleen bij een positief saldo. -/
  ontheven : Bool := false
  saldoPositief : Bool := true
  /-- Lid 3: verdeeld volgens art. 4:13, en wat de echtgenoot koos. -/
  verdeeldNaar13 : Bool := false
  keuzeEchtgenoot : Option Erfkeuze := none
  deriving DecidableEq, Repr

/-- Art. 4:202: moet de nalatenschap volgens de wet worden vereffend? -/
@[artikel "4:202" 1, artikel "4:202" 2, artikel "4:202" 3]
def Vereffeningsvraag.moet (v : Vereffeningsvraag) : Bool :=
  let beneficiair := if v.verdeeldNaar13 then v.keuzeEchtgenoot == some .beneficiair else v.keuzes.contains (some .beneficiair)
  v.rechtbankBenoemdeVereffenaar || (beneficiair && !v.executeurToontRuimschoots && !(v.ontheven && v.saldoPositief))

/-- **Bij een wettelijke verdeling dwingt een beneficiair kind moeder niet tot een vereffening**; dat gebeurt alleen als zij zelf zo aanvaardt. Een executeur met genoeg geld voorkomt haar ook. -/
theorem art4_202_moeder : ({ keuzes := [some .beneficiair, some .zuiver] } : Vereffeningsvraag).moet = true ∧ ({ keuzes := [some .beneficiair, some .zuiver], verdeeldNaar13 := true, keuzeEchtgenoot := some .zuiver } : Vereffeningsvraag).moet = false ∧
    ({ keuzes := [some .beneficiair], executeurToontRuimschoots := true } : Vereffeningsvraag).moet = false ∧ ({ keuzes := [some .beneficiair], ontheven := true, saldoPositief := false } : Vereffeningsvraag).moet = true ∧
    ({ keuzes := [some .zuiver], rechtbankBenoemdeVereffenaar := true } : Vereffeningsvraag).moet = true := by decide

/-- **Moet er worden vereffend, dan is de executeur zijn taak kwijt en worden alle erfgenamen vereffenaar.** -/
theorem art4_202_gevolgen (v : Vereffeningsvraag) (h : v.moet = true) (hk : v.keuzes.contains (some .beneficiair) = true) : art4_195_vereffenaar v.keuzes v.moet true false = true ∧ Beheerderseinde.vereffeningVerplicht.eindigt .executeur = true := by
  refine ⟨?_, by decide⟩
  simp only [art4_195_vereffenaar, h, hk]; decide

/-- Wie de rechtbank om een vereffenaar vraagt. -/
@[artikel "4:203" 1, artikel "4:204" 1]
inductive Benoemingsverzoeker where
  | erfgenaam
  | belanghebbende
  | openbaarMinisterie
  | schuldeiserNalatenschap
  /-- Een andere schuldeiser van een erfgenaam. -/
  | priveschuldeiserErfgenaam
  deriving DecidableEq, Repr

/-- Wat er mis is met de afwikkeling (art. 4:203 lid 1 en 4:204 lid 1). -/
@[artikel "4:203" 1, artikel "4:204" 1]
inductive Afwikkelingsprobleem where
  | geen
  /-- Art. 4:203 onder b: de beheerder schiet ernstig tekort, is ongeschikt of stelde de gelaste zekerheid niet. -/
  | slechteBeheerder
  /-- Art. 4:203 onder b: de schulden blijken hoger dan de baten. -/
  | tekort
  /-- Er wordt al verdeeld voordat er is vereffend, of voordat de opeisbare schulden zijn voldaan. -/
  | teVroegVerdeeld
  /-- Art. 4:204 onder a: geen of misschien geen erfgenamen, of niemand die beheert. -/
  | onbeheerd
  /-- Art. 4:204 onder b: gevaar niet ten volle of niet op tijd te worden betaald, om een van de genoemde redenen. -/
  | gevaarVoorBetaling
  /-- Art. 4:204 onder c: gedrag van erfgenamen of executeur schaadt hun belangen ernstig. -/
  | ernstigGeschaad
  deriving DecidableEq, Repr

/-- Art. 4:203 en 4:204: kan de rechtbank een vereffenaar benoemen? `beneficiair`: de nalatenschap is onder voorrecht van boedelbeschrijving aanvaard. Bij een wettelijke verdeling gelden onder b en c van art. 4:204 ook voor de hele gemeenschap (lid 2). -/
@[artikel "4:203" 1, artikel "4:204" 1, artikel "4:204" 2]
def Benoemingsverzoeker.kan (v : Benoemingsverzoeker) (beneficiair : Bool) (p : Afwikkelingsprobleem) : Bool :=
  if beneficiair then match v with
    | .erfgenaam => true
    | _ => [Afwikkelingsprobleem.slechteBeheerder, .tekort, .teVroegVerdeeld].contains p
  else match p with
    | .onbeheerd => true
    | .teVroegVerdeeld | .gevaarVoorBetaling => v == .schuldeiserNalatenschap
    | .ernstigGeschaad => v == .priveschuldeiserErfgenaam
    | _ => false

/-- **Na een beneficiaire aanvaarding kan een erfgenaam zonder reden om een vereffenaar vragen, na een zuivere niet.** Een schuldeiser die op zijn geld moet wachten, kan het dan wel. -/
theorem art4_203_erfgenaam : Benoemingsverzoeker.erfgenaam.kan true .geen = true ∧ Benoemingsverzoeker.erfgenaam.kan false .geen = false ∧ Benoemingsverzoeker.erfgenaam.kan false .tekort = false ∧
    Benoemingsverzoeker.schuldeiserNalatenschap.kan false .gevaarVoorBetaling = true ∧ Benoemingsverzoeker.priveschuldeiserErfgenaam.kan false .gevaarVoorBetaling = false := by decide

/-- Het middel van art. 3:193 is bij een nalatenschap hetzelfde als dat van art. 4:204: een schuldeiser die gevaar loopt en een geschade privéschuldeiser kunnen om een vereffenaar vragen. -/
theorem art4_204_als3_193 : (Schuldeiserspositie.middelen { verhaalbaarOpGemeenschap := true, verdelingVoorBetalingOfGevaar := true } .nalatenschap).contains .vereffenaar = Benoemingsverzoeker.schuldeiserNalatenschap.kan false .gevaarVoorBetaling ∧
    (Schuldeiserspositie.middelen { verhaalbaarOpGemeenschap := false, ernstigGeschaadDoorDeelgenoten := true } .nalatenschap).contains .vereffenaar = Benoemingsverzoeker.priveschuldeiserErfgenaam.kan false .ernstigGeschaad := by decide

/-- Art. 4:203 lid 2: treedt de benoemde vereffenaar in de plaats van de erfgenamen? -/
@[artikel "4:203" 2]
def art4_203_erfgenamenNogVereffenaar (rechterBenoemde : Bool) : Bool := !rechterBenoemde

/-- Art. 4:205: kan de rechtbank ook laten vereffenen voor de schuldeisers van wie verwierp? Als die een van hen klaarblijkelijk benadeelt en hij het vraagt. -/
@[artikel "4:205"]
def art4_205_medeVoorSchuldeisers (verworpen klaarblijkelijkBenadeeld verzoek : Bool) : Bool := verworpen && klaarblijkelijkBenadeeld && verzoek

/-- Art. 4:219: wat de schuldeisers van wie verwierp samen krijgen: hoogstens wat hem van het overschot zou zijn toegekomen. -/
@[artikel "4:219"]
def art4_219_voorSchuldeisersVerwerper (medeVoorHen : Bool) (overschot : Nat) (deelTeller deelNoemer : Nat) (vorderingen : List Nat) : List Nat := if medeVoorHen then verdeelGroep (overschot * deelTeller / deelNoemer) vorderingen else vorderingen.map fun _ => 0

/-- **Een erfenis weigeren om je schuldeisers dwars te zitten, helpt niet.** Zij kunnen de verwerping niet vernietigen (art. 4:190 lid 4), maar wel bij jouw deel van het overschot, en nooit bij dat van je broer. -/
theorem art4_205_dwars (o : Nat) (v : List Nat) : art4_205_medeVoorSchuldeisers true true true = true ∧ art4_190_vernietigbaar .benadeling = .geldig ∧ (art4_219_voorSchuldeisersVerwerper true o 1 2 v).sum ≤ o * 1 / 2 ∧
    art4_219_voorSchuldeisersVerwerper true 60000 1 2 [40000] = [30000] ∧ art4_219_voorSchuldeisersVerwerper false 60000 1 2 [40000] = [0] ∧ art4_203_erfgenamenNogVereffenaar true = false :=
  ⟨by decide, by decide, verdeelGroep_nietMeer _ _, by decide, by decide, rfl⟩

/-! ## De vereffenaar en de rechter (art. 4:206–4:210) -/

/-- Een beslissing om een vereffenaar te benoemen (art. 4:206 lid 1 en 4). -/
@[artikel "4:206" 1, artikel "4:206" 4]
structure Vereffenaarsbenoeming where
  /-- Verzoeker, bekende erfgenamen, boedelnotaris en executeur zijn gehoord of opgeroepen. -/
  allenGehoordOfOpgeroepen : Bool := true
  gewijsde : Option Dag := none
  /-- Uitvoerbaar bij voorraad, en de dag waarop de griffier het meedeelde. -/
  meegedeeldBijVoorraad : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:206 lid 4: de dag waarop hij vereffenaar wordt: bij gewijsde op de dag zelf, bij voorraad de dag na de mededeling. -/
@[artikel "4:206" 1, artikel "4:206" 4]
def Vereffenaarsbenoeming.vanaf (v : Vereffenaarsbenoeming) : Option Dag := if v.allenGehoordOfOpgeroepen then (v.meegedeeldBijVoorraad.map (· + 1)).or v.gewijsde else none

/-- Art. 4:206 lid 3: het loon: wat de kantonrechter vóór de uitdelingslijst vaststelt. Een vast percentage kent de wet niet, anders dan bij executeur en bewindvoerder. -/
@[artikel "4:206" 3]
def art4_206_loon (doorRechterBenoemd : Bool) (vastgesteld : Nat) : Nat := if doorRechterBenoemd then vastgesteld else 0

/-- **Een kind dat vereffenaar is omdat het beneficiair aanvaardde, krijgt er niets voor.** Een benoemde vereffenaar wel, en zijn loon gaat voor alle legaten en legitieme porties. -/
theorem art4_206_kind (n : Nat) (f : Bool) : art4_206_loon false n = 0 ∧ art4_206_loon true n = n ∧ Nalatenschapsschuld.vereffening.rang f = 0 ∧ ({ meegedeeldBijVoorraad := some 9 } : Vereffenaarsbenoeming).vanaf = some 10 ∧
    ({ gewijsde := some 9 } : Vereffenaarsbenoeming).vanaf = some 9 ∧ ({ allenGehoordOfOpgeroepen := false, gewijsde := some 9 } : Vereffenaarsbenoeming).vanaf = none := by cases f <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:206 lid 2, 5 en 6 en 4:207: kan een erfgenaam of executeur zelf worden benoemd? Ja, met waarborgen; meer vereffenaars mogen ieder alleen handelen (`meerBeheerders`), zij verliezen hun taak door dood of insolventie (`Beheerderseinde`), en worden in de Staatscourant bekendgemaakt. -/
@[artikel "4:206" 2, artikel "4:206" 5, artikel "4:206" 6, artikel "4:207"]
def Beheerderseinde.vereffenaarOpgevolgd (e : Beheerderseinde) (nogNietGeeindigd : Bool) : Bool := e.eindigt .vereffenaar && nogNietGeeindigd

/-- **Gaat de vereffenaar failliet, dan benoemt de rechter een ander**, en hij legt rekening af aan zijn opvolger. -/
theorem art4_206_failliet : (Beheerderseinde.beletsel .failliet).vereffenaarOpgevolgd true = true ∧ Beheerderseinde.voltooid.vereffenaarOpgevolgd false = false ∧ rekeningAan (some "nieuwe vereffenaar") = "nieuwe vereffenaar" := by decide

/-- Wie in de vereffening beslist (art. 4:208 lid 2 en 4:209 lid 1). -/
@[artikel "4:208" 1, artikel "4:208" 2, artikel "4:209" 1]
inductive Vereffeningsrechter where
  | kantonrechter
  | rechterCommissaris
  | rechtbank
  deriving DecidableEq, Repr

/-- De onderwerpen. -/
@[artikel "4:208" 2, artikel "4:209" 1, artikel "4:218" 3]
inductive Vereffeningsbeslissing where
  /-- Taken die deze afdeling aan de kantonrechter geeft. -/
  | gewoneTaak
  /-- Art. 4:209: kosteloos vereffenen of opheffen. -/
  | kosteloosOfOpheffen
  /-- Art. 4:218 lid 3: het verzet tegen de rekening of uitdelingslijst. -/
  | verzet
  deriving DecidableEq, Repr

@[artikel "4:208" 1, artikel "4:208" 2, artikel "4:209" 1, artikel "4:218" 3]
def Vereffeningsbeslissing.rechter (b : Vereffeningsbeslissing) (rechterCommissarisBenoemd : Bool) : Vereffeningsrechter :=
  if !rechterCommissarisBenoemd then .kantonrechter else match b with
    | .gewoneTaak => .rechterCommissaris
    | .kosteloosOfOpheffen | .verzet => .rechtbank

/-- Art. 4:208 lid 2 onder b, 4:211 lid 3, 4:214 lid 5 en 4:218 lid 1: waar de stukken ter inzage liggen. -/
@[artikel "4:208" 2, artikel "4:211" 3, artikel "4:214" 5, artikel "4:218" 1]
def stukkenTerInzage (boedelnotaris : Option String) : String := boedelnotaris.getD "griffie van de rechtbank"

/-- **Is er een rechter-commissaris, dan beslist die niet over klachten tegen zijn eigen lijst, maar de rechtbank.** -/
theorem art4_208_verzet : Vereffeningsbeslissing.verzet.rechter true = .rechtbank ∧ Vereffeningsbeslissing.gewoneTaak.rechter true = .rechterCommissaris ∧ (∀ b, Vereffeningsbeslissing.rechter b false = .kantonrechter) ∧
    stukkenTerInzage none = "griffie van de rechtbank" := ⟨rfl, rfl, fun _ => rfl, rfl⟩

/-- Art. 4:209 lid 2: hoe de kosten na opheffing worden gedragen: eerst de boedel, de rest door erfgenamen die met hun hele vermogen aansprakelijk zijn. Eerst het deel van de boedel, dan dat van hen. -/
@[artikel "4:209" 1, artikel "4:209" 2, artikel "4:209" 4]
def art4_209_kosten (kosten baten : Nat) (erfgenaamGeheelAansprakelijk : Bool) : Nat × Nat := (min kosten baten, if erfgenaamGeheelAansprakelijk then kosten - baten else 0)

/-- Art. 4:209 lid 5: kan na de opheffing opnieuw om een vereffenaar worden gevraagd? Alleen als de verzoeker aantoont dat er genoeg baten zijn voor de kosten. Wat overblijft gaat naar wie art. 4:226 aanwijst (lid 3). -/
@[artikel "4:209" 3, artikel "4:209" 5]
def art4_209_opnieuw (aangetoondeBaten kosten : Nat) : Bool := decide (kosten ≤ aangetoondeBaten)

/-- **Een lege boedel wordt niet eindeloos afgewikkeld**: de rechter heft op, en wie beneficiair aanvaardde betaalt niets bij. -/
theorem art4_209_leeg : art4_209_kosten 3000 500 false = (500, 0) ∧ art4_209_kosten 3000 500 true = (500, 2500) ∧ art4_209_opnieuw 2000 3000 = false ∧ art4_209_opnieuw 3000 3000 = true := by decide

/-- Art. 4:210: moet de vereffenaar inlichtingen geven en aanwijzingen volgen? Altijd; getuigen en deskundigen horen kan alleen een rechter-commissaris (lid 2). Eerst de plicht, dan de bevoegdheid. -/
@[artikel "4:210" 1, artikel "4:210" 2]
def art4_210_toezicht (rechterCommissarisBenoemd : Bool) : Bool × Bool := (true, rechterCommissarisBenoemd)

vereist Faillissementswet art "66" voor art4_210_toezicht omdat "getuigen en deskundigen horen zoals een rechter-commissaris in een faillissement"

theorem art4_210_getuigen : (art4_210_toezicht false).2 = false ∧ (art4_210_toezicht false).1 = true ∧ (art4_210_toezicht true).2 = true := ⟨rfl, rfl, rfl⟩

/-! ## Beheren en schulden verzamelen (art. 4:211–4:214) -/

/-- Art. 4:211 lid 1: als welke schuld een last telt die geld of een goed kost: als een legaat. -/
@[artikel "4:211" 1]
def art4_211_last : Nalatenschapsschuld := .legaat

/-- Art. 4:211 lid 2: kan een erfgenaam tijdens de vereffening over de goederen of zijn aandeel beschikken? Alleen met medewerking van de vereffenaar of een machtiging; net als onder een executeur (art. 4:145). -/
@[artikel "4:211" 2]
def art4_211_erfgenaamBeschikt (medewerkingOfMachtiging : Bool) : Bool := art4_145_erfgenaamBeschikt true false false medewerkingOfMachtiging

/-- Wie de boedelbeschrijving mag inzien (art. 4:211 lid 3). -/
@[artikel "4:211" 3, artikel "4:211" 4]
inductive Inzagevrager where
  | erfgenaam
  | schuldeiserNalatenschap
  /-- Een andere schuldeiser van een erfgenaam. -/
  | priveschuldeiser (gemachtigd : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:211 lid 3 en 4: mag hij de beschrijving inzien? `ontheven`: de kantonrechter onthief beneficiaire erfgenamen van de terinzagelegging. -/
@[artikel "4:211" 3, artikel "4:211" 4]
def Inzagevrager.inzage (i : Inzagevrager) (ontheven : Bool) : Bool := !ontheven && match i with
  | .erfgenaam | .schuldeiserNalatenschap => true
  | .priveschuldeiser g => g
  | .ander => false

/-- **De incassant van je broer mag niet zomaar in vaders boedel kijken, de schuldeiser van vader wel.** Verkopen kan een erfgenaam intussen niet, en een last deelt mee met de legaten. -/
theorem art4_211_inzage : (Inzagevrager.priveschuldeiser false).inzage false = false ∧ Inzagevrager.schuldeiserNalatenschap.inzage false = true ∧ Inzagevrager.schuldeiserNalatenschap.inzage true = false ∧
    art4_211_erfgenaamBeschikt false = false ∧ art4_211_last.rang false = Nalatenschapsschuld.legaat.rang false := by decide

/-- Art. 4:211 lid 5: wie wijst de boedelnotaris aan als die er nog niet is? De door de rechter benoemde vereffenaar kan dat; is er al een, dan blijft die. -/
@[artikel "4:211" 5]
def art4_211_boedelnotaris (bestaande aangewezenDoorVereffenaar : Option String) (doorRechterBenoemd : Bool) : Option String := bestaande.or (if doorRechterBenoemd then aangewezenDoorVereffenaar else none)

theorem art4_211_notarisBlijft (a : String) (b : Option String) (r : Bool) : art4_211_boedelnotaris (some a) b r = some a ∧ art4_211_boedelnotaris none b false = none := ⟨rfl, rfl⟩

/-- Art. 4:212: wat een vertegenwoordiger of benoemde vereffenaar moet betalen die opzettelijk goederen aan de schuldeisers onttrok: de hele vordering, tenzij hij bewijst dat de schade lager is. -/
@[artikel "4:212"]
def art4_212_aansprakelijkVoor (opzet : Bool) (vordering : Nat) (bewezenSchade : Option Nat) : Nat := if opzet then (bewezenSchade.elim vordering (min vordering)) else 0

/-- **Wie sjoemelt, moet zelf bewijzen dat het meeviel.** -/
theorem art4_212_bewijs (v : Nat) (b : Option Nat) : art4_212_aansprakelijkVoor true v none = v ∧ art4_212_aansprakelijkVoor true 8000 (some 3000) = 3000 ∧ art4_212_aansprakelijkVoor false v b = 0 := ⟨rfl, by decide, rfl⟩

/-- Art. 4:213: kan de rechtbank ook een vereffenaar voor de ontbonden huwelijksgemeenschap benoemen? Op verzoek van de vereffenaar, zolang de gemeenschap niet al voor het overlijden was verdeeld. -/
@[artikel "4:213"]
def art4_213_ookGemeenschap (inGemeenschapGehuwd verzoekVereffenaar alVoorOverlijdenVerdeeld : Bool) : Bool := inGemeenschapGehuwd && verzoekVereffenaar && !alVoorOverlijdenVerdeeld

/-- Dezelfde regels gelden als beide echtgenoten afstand van de gemeenschap deden (art. 1:108): ook dan volgt vereffening volgens Boek 4. -/
theorem art4_213_enAfstand : art4_213_ookGemeenschap true true false = true ∧ art4_213_ookGemeenschap true true true = false ∧ art1_108_vereffenen true true = true := by decide

/-- Hoe de vereffenaar een schuldeiser oproept (art. 4:214 lid 1 en 2). -/
@[artikel "4:214" 1, artikel "4:214" 2]
inductive Oproepwijze where
  | openlijk
  | perBrief
  /-- Zijn adres bleef onbekend: melden aan de kantonrechter. -/
  | meldenAanKantonrechter
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 1 en 2 met 4:221 lid 1: wat hij moet doen. De openlijke oproep hoeven erfgenamen-vereffenaars alleen als de kantonrechter dat bepaalt; de brief aan bekende schuldeisers altijd. -/
@[artikel "4:214" 1, artikel "4:214" 2, artikel "4:221" 1]
def oproepen (doorRechterBenoemd kantonrechterBepaalt bekendeSchuldeiser adresBekend : Bool) : List Oproepwijze :=
  (if doorRechterBenoemd || kantonrechterBepaalt then [.openlijk] else []) ++ if bekendeSchuldeiser then [if adresBekend then .perBrief else .meldenAanKantonrechter] else []

/-- **Erfgenamen die zelf vereffenen, hoeven geen advertentie te zetten, maar moeten bekende schuldeisers wel schrijven.** -/
theorem art4_214_schrijven : oproepen false false true true = [.perBrief] ∧ oproepen true false true true = [.openlijk, .perBrief] ∧ oproepen false false true false = [.meldenAanKantonrechter] ∧ oproepen false false false false = [] := by decide

/-- Art. 4:214 lid 3–5: wat met een ingediende vordering gebeurt: erkend of betwist op de lijst; bij betwisting onverwijld bericht met redenen. De aanmelding stuit de verjaring (`aanmeldingStuit`). -/
@[artikel "4:214" 4, artikel "4:214" 5]
structure IngediendeVordering where
  bedrag : Nat
  betwist : Bool
  /-- Onverwijld en met redenen bericht (lid 4). -/
  berichtVerstuurd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 4 en 5: klopt de behandeling van de vordering, zodat zij op de lijst kan? -/
@[artikel "4:214" 4, artikel "4:214" 5]
def IngediendeVordering.opLijst (v : IngediendeVordering) : Bool := !v.betwist || v.berichtVerstuurd

/-- Betwist de vereffenaar een rekening, dan mag de schuldeiser dat niet pas op de lijst ontdekken. -/
theorem art4_214_betwist : (IngediendeVordering.mk 500 true false).opLijst = false ∧ (IngediendeVordering.mk 500 true true).opLijst = true ∧ (IngediendeVordering.mk 500 false false).opLijst = true := by decide

/-! ## Te gelde maken, terughalen en verrekenen (art. 4:215–4:217) -/

/-- Een goed dat de vereffenaar wil verkopen (art. 4:215 lid 1–3). -/
@[artikel "4:215" 1, artikel "4:215" 2, artikel "4:215" 3]
structure Vereffeningsverkoop where
  nodigVoorSchulden : Bool
  /-- Een schuldeiser, zoals een legataris, kan juist dit goed opeisen; dan komt het zoveel mogelijk als laatste. -/
  opeisbaarDoorSchuldeiser : Bool := false
  andereGoederenOver : Bool := false
  /-- Een erfgenaam, vruchtgebruiker van de nalatenschap (lid 3) of die schuldeiser heeft bezwaar. -/
  bezwaar : Bool := false
  gelegenheidKantonrechter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:215 lid 1–3: handelt de vereffenaar hiermee zoals het hoort? -/
@[artikel "4:215" 1, artikel "4:215" 2, artikel "4:215" 3]
def Vereffeningsverkoop.correct (v : Vereffeningsverkoop) : Bool := v.nodigVoorSchulden && !(v.opeisbaarDoorSchuldeiser && v.andereGoederenOver) && (!v.bezwaar || v.gelegenheidKantonrechter)

/-- **Het schilderij dat aan de nicht is vermaakt, wordt als laatste verkocht.** De vereffenaar heeft dezelfde grens als de executeur: alleen wat voor de schulden nodig is. -/
theorem art4_215_schilderij (n b g : Bool) : ({ nodigVoorSchulden := true, opeisbaarDoorSchuldeiser := true, andereGoederenOver := true } : Vereffeningsverkoop).correct = false ∧
    ({ nodigVoorSchulden := n, bezwaar := b, gelegenheidKantonrechter := g } : Vereffeningsverkoop).correct = ({ nodigVoorSchuldenOfLasten := n, bezwaar := b, gelegenheidGegeven := g } : Tegeldemaking).correct := by
  cases n <;> cases b <;> cases g <;> decide

/-- Art. 4:215 lid 4: kan de vereffenaar zelf koper zijn? Alleen als de inhoud van de handeling zo vaststaat dat strijd van belangen is uitgesloten (art. 3:68). -/
@[artikel "4:215" 4]
def art4_215_zelfKopen (inhoudStaatVast : Bool) : Bool := art3_68_selbsteintritt none inhoudStaatVast

/-- Art. 4:215 lid 5: wie bij een levensverzekering zonder onherroepelijke begunstigde welke rol uit art. 22a van de Faillissementswet heeft. -/
@[artikel "4:215" 5]
def art4_215_lid5_rol (verdeeldNaar13 : Bool) : String → Option String
  | "curator" => some "vereffenaar"
  | "rechter-commissaris" => some "kantonrechter"
  | "verzekeringnemer" => some (if verdeeldNaar13 then "echtgenoot" else "erfgenamen")
  | _ => none

vereist Faillissementswet art "22a" voor art4_215_lid5_rol omdat "wat er met een levensverzekering in de boedel gebeurt"

/-- De vereffenaar verkoopt het huis niet aan zichzelf voor een prijs die hij zelf bepaalt. -/
theorem art4_215_zichzelf : art4_215_zelfKopen false = false ∧ art4_215_zelfKopen true = true ∧ art4_215_lid5_rol true "verzekeringnemer" = some "echtgenoot" ∧ art4_215_lid5_rol false "verzekeringnemer" = some "erfgenamen" := by decide

/-- Art. 4:216: wat een benoemde vereffenaar van een legataris kan terugvorderen: tot drie jaar na de uitkering, voor zover nodig voor de schulden a tot en met g. De legataris mag het goed houden als hij het bedrag betaalt (art. 4:122 lid 1). -/
@[artikel "4:216"]
def art4_216_terug (doorRechterBenoemd : Bool) (uitgekeerd tekortAtotG : Nat) (uitkering op : Dag) : Nat := if doorRechterBenoemd && decide (op ≤ jarenLater uitkering 3) then min uitgekeerd tekortAtotG else 0

/-- **Een legaat is drie jaar lang niet helemaal zeker**, maar alleen een door de rechter benoemde vereffenaar kan het terughalen, niet de erfgenamen zelf. -/
theorem art4_216_drieJaar : art4_216_terug true 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2027, 5, 1⟩) = 2000 ∧ art4_216_terug true 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2027, 5, 2⟩) = 0 ∧
    art4_216_terug false 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2024, 5, 2⟩) = 0 ∧ (Verminderkeuze.bijbetalen.gevolg 5000 2000) = (true, -2000) := by decide +kernel

/-- Art. 4:217: welk artikel van de Faillissementswet de verrekening regelt: art. 53 voor wie schuldenaar en schuldeiser is, art. 56 voor een deelgenoot in een gemeenschap die tijdens de vereffening wordt verdeeld. -/
@[artikel "4:217" 1, artikel "4:217" 2]
def art4_217_verrekening (deelgenootInVerdeeldeGemeenschap : Bool) : Nat := if deelgenootInVerdeeldeGemeenschap then 56 else 53

vereist Faillissementswet art "53" voor art4_217_verrekening omdat "verrekenen met de boedel kan alleen als schuld en vordering voor het overlijden ontstonden"
vereist Faillissementswet art "56" voor art4_217_verrekening omdat "toerekening bij verdeling van een gemeenschap tijdens de vereffening"

theorem art4_217_twee : art4_217_verrekening true = 56 ∧ art4_217_verrekening false = 53 := by decide

/-! ## Uitdelen (art. 4:218–4:221) -/

/-- Art. 4:218 lid 1 en 3: de laatste dag voor rekening en uitdelingslijst (zes maanden na de indientermijn, of verlengd) en voor verzet (een maand na de bekendmaking). -/
@[artikel "4:218" 1, artikel "4:218" 2, artikel "4:218" 3]
def art4_218_termijnen (indienenTot : Dag) (verlengdTot : Option Dag) (bekendgemaakt : Dag) : Dag × Option Dag := (verlengdTot.getD (maandenLater indienenTot 6), AlgemeneTermijnenwet.einddag bekendgemaakt (.maanden 1))

theorem art4_218_voorbeeld : art4_218_termijnen (Datum.nr ⟨2026, 3, 31⟩) none (Datum.nr ⟨2026, 9, 1⟩) = (Datum.nr ⟨2026, 9, 30⟩, some (Datum.nr ⟨2026, 10, 1⟩)) := by decide +kernel

/-- Een vordering die niet gewoon in geld en opeisbaar is (art. 4:218 lid 4). -/
@[artikel "4:218" 4]
inductive BijzondereVordering where
  | geld
  /-- Levering van een goed, of een beperkt recht daarop; `tekortVraagtHet`: er is te weinig om het goed af te geven. -/
  | goed (tekortVraagtHet : Bool)
  /-- Niet in geld, of onder een opschortende voorwaarde; `verzoek`: de schuldeiser wil op de lijst. -/
  | nietInGeldOfVoorwaardelijk (verzoek : Bool)
  /-- De legitieme die nog niet opeisbaar is door art. 4:81 lid 2, 4:82 of 4:83. -/
  | uitgesteldeLegitieme
  deriving DecidableEq, Repr

/-- Hoe zij op de uitdelingslijst komt. -/
@[artikel "4:218" 4]
inductive Lijstplaats where
  | inGeld
  /-- Het goed zelf wordt geleverd. -/
  | inNatura
  | nietOpgenomen
  deriving DecidableEq, Repr

@[artikel "4:218" 4]
def BijzondereVordering.plaats : BijzondereVordering → Lijstplaats
  | .geld => .inGeld
  | .goed tekort => if tekort then .inGeld else .inNatura
  | .nietInGeldOfVoorwaardelijk verzoek => if verzoek then .inGeld else .nietOpgenomen
  | .uitgesteldeLegitieme => .nietOpgenomen

vereist Faillissementswet art "180" voor BijzondereVordering.plaats omdat "de uitdelingslijst, de berekening van vorderingen en het verzet volgen de Faillissementswet (art. 4:218 lid 5)"

/-- Art. 4:218 lid 5: wat ieder op de lijst krijgt: in de rangen van art. 4:7 lid 2, en binnen een rang naar evenredigheid. Voorrang uit Boek 3 en de rekenregels van de Faillissementswet staan hier niet in. -/
@[artikel "4:218" 5]
def uitdelingslijst (b : Boedel) : List (List Nat) := b.voldoening

/-- **Een onterfd kind dat op moeders dood moet wachten, staat niet op de lijst van vader**; het heeft zijn verhaal later (art. 4:220 lid 4). Een goed gaat pas in geld over als er te weinig is. -/
theorem art4_218_lijst (b : Boedel) : BijzondereVordering.uitgesteldeLegitieme.plaats = .nietOpgenomen ∧ (BijzondereVordering.goed false).plaats = .inNatura ∧ ((uitdelingslijst b).map List.sum).sum ≤ b.goederen := ⟨rfl, rfl, art4_7_nietMeer b⟩

/-- Art. 4:220 lid 1: wat met geld gebeurt dat na de uitkering niet is opgehaald: na zes maanden geeft een benoemde vereffenaar het in consignatie. -/
@[artikel "4:220" 1]
def art4_220_consigneren (doorRechterBenoemd : Bool) (lijstVerbindend op : Dag) (opgehaald : Bool) : Bool := doorRechterBenoemd && !opgehaald && decide (maandenLater lijstVerbindend 6 < op)

/-- Een schuldeiser die te laat of te weinig kreeg (art. 4:220 lid 2–4). -/
@[artikel "4:220" 2, artikel "4:220" 3, artikel "4:220" 4]
structure LateSchuldeiser where
  schuld : Nat
  soort : Nalatenschapsschuld
  /-- Onverkochte goederen en saldo van de nalatenschap. -/
  nogInBoedel : Nat
  /-- Wat een legataris volgens de lijst kreeg. -/
  legaatUitgekeerd : Nat := 0
  lijstVerbindend : Dag
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 4:220 lid 2 en 3: wat hij uit de boedel krijgt en wat van een legataris: eerst de boedel; het verhaal op legatarissen alleen voor schulden a tot en met g en tot drie jaar na het verbindend worden van de lijst. -/
@[artikel "4:220" 2, artikel "4:220" 3]
def LateSchuldeiser.verhaal (l : LateSchuldeiser) : Nat × Nat :=
  let uitBoedel := min l.schuld l.nogInBoedel
  (uitBoedel, if !l.soort.alsLegaat && decide (l.op ≤ jarenLater l.lijstVerbindend 3) then min (l.schuld - uitBoedel) l.legaatUitgekeerd else 0)

/-- **De loodgieter die zich te laat meldt, moet het doen met wat er nog is, en kan daarna drie jaar bij de legatarissen terecht.** Een vergeten legataris kan dat niet. -/
theorem art4_220_loodgieter : let l : LateSchuldeiser := { schuld := 3000, soort := .vanErflater, nogInBoedel := 1000, legaatUitgekeerd := 5000, lijstVerbindend := Datum.nr ⟨2024, 5, 1⟩, op := Datum.nr ⟨2027, 5, 1⟩ }
    l.verhaal = (1000, 2000) ∧ { l with op := Datum.nr ⟨2027, 5, 2⟩ }.verhaal = (1000, 0) ∧ { l with soort := .legaat }.verhaal = (1000, 0) ∧
    art4_220_consigneren true (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2024, 11, 2⟩) false = true ∧ art4_220_consigneren true (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2024, 11, 1⟩) false = false := by decide +kernel

/-- Art. 4:220 lid 4: wie een legitimaris aanspreekt als zijn uitgestelde vordering opeisbaar wordt: de erfgenaam of legataris op wie dat deel van de schuld rust (art. 4:87 lid 5 en 6). -/
@[artikel "4:220" 4]
def art4_220_legitimaris (o : Legitiemeopeisbaarheid) (op : Dag) (deelOpHem : Nat) : Nat := if o.opeisbaar op then deelOpHem else 0

/-- Overlijdt de weduwe, dan kan het kind de uitgestelde legitieme alsnog bij haar nalatenschap halen; eerder niet. -/
theorem art4_220_naOverlijden (b d : Dag) (n : Nat) (h : maandenLater b 6 < d) : art4_220_legitimaris { begin' := b, voorwaarde82 := some .echtgenoot, langstlevende := { overleden := some d } } d n = n ∧
    art4_220_legitimaris { begin' := b, voorwaarde82 := some .echtgenoot } d n = 0 := by simp [art4_220_legitimaris, Legitiemeopeisbaarheid.opeisbaar, Uitstelgerechtigde.uitstelMogelijk, h]

/-- Art. 4:221: moet deze vereffenaar rekening en uitdelingslijst neerleggen? Erfgenamen alleen als de kantonrechter dat bepaalt (lid 1); een benoemde niet als alle bekende schulden ten volle zijn betaald of hij is vrijgesteld, wat niet kan als een schuldeiser bezwaar maakt (lid 2). Zonder neerlegging krijgen de gerechtigden tot het overschot rekening zoals bij een bewindvoerder (lid 3). -/
@[artikel "4:221" 1, artikel "4:221" 2, artikel "4:221" 3]
def art4_221_neerleggen (doorRechterBenoemd kantonrechterBepaalt allesVoldaan vrijgesteld bezwaarSchuldeiser : Bool) : Bool :=
  if doorRechterBenoemd then !(allesVoldaan || (vrijgesteld && !bezwaarSchuldeiser)) else kantonrechterBepaalt

/-- **Familie die zelf vereffent, kan het meestal zonder papierwinkel; een benoemde vereffenaar alleen als iedereen zijn geld heeft.** -/
theorem art4_221_papier : art4_221_neerleggen false false false false false = false ∧ art4_221_neerleggen true false false false false = true ∧ art4_221_neerleggen true false true false true = false ∧ art4_221_neerleggen true false false true true = true := by decide

/-! ## Tijdens en na de vereffening (art. 4:222–4:226) -/

/-- Art. 4:222: welke artikelen over de gemeenschap (Boek 3, titel 7) tijdens de vereffening gelden. Van art. 3:170 alleen lid 1, van art. 3:194 alleen lid 2. -/
@[artikel "4:222"]
def art4_222_geldt (artikelnummer lid : Nat) : Bool := [166, 167, 169].contains artikelnummer || (artikelnummer == 170 && lid == 1) || (artikelnummer == 194 && lid == 2)

/-- **Zolang er wordt vereffend, kan geen erfgenaam verdeling eisen**, maar wie iets achterhoudt, verliest zijn aandeel daarin toch: art. 3:178 geldt niet, art. 3:194 lid 2 wel. -/
theorem art4_222_achterhouden : art4_222_geldt 178 1 = false ∧ art4_222_geldt 194 2 = true ∧ art4_222_geldt 194 1 = false ∧ voorbeeldBoedel.verzwegenGoed 6000 "A" { naam := "A" } = 0 := by decide

/-- Een schuldeiser die tijdens de vereffening tegen de goederen optreedt (art. 4:223). -/
@[artikel "4:223" 1, artikel "4:223" 2, artikel "4:223" 3]
inductive Executiepoging where
  /-- Lid 1: hij kon het ook in een faillissement, zoals een hypotheekhouder of wie een retentierecht heeft. -/
  | separatist
  | gewoneSchuldeiser
  /-- Lid 2: laten vaststellen dat hij een vordering of voorrang heeft. -/
  | vonnisVragen
  /-- Lid 2: een vonnis tegen de vereffenaar uitvoeren op eigen goederen van een geheel aansprakelijke erfgenaam; `wasPartij`: die was zelf partij in het geding. -/
  | opErfgenaam (geheelAansprakelijk wasPartij : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:223 lid 1 en 2: kan het? Beslagen die er al lagen, kan de kantonrechter voor de vereffening opheffen (lid 3). -/
@[artikel "4:223" 1, artikel "4:223" 2]
def Executiepoging.kan : Executiepoging → Bool
  | .separatist | .vonnisVragen => true
  | .gewoneSchuldeiser => false
  | .opErfgenaam a p => a && p

/-- Art. 4:223 lid 3: kan de kantonrechter een beslag opheffen? Op verzoek van de vereffenaar, voor zover nodig voor de vereffening. -/
@[artikel "4:223" 3]
def art4_223_beslagOpheffen (verzoekVereffenaar nodig : Bool) : Bool := verzoekVereffenaar && nodig

vereist Faillissementswet art "57" voor Executiepoging.kan omdat "art. 57 tot en met 60 gelden tijdens de vereffening, met de kantonrechter als er geen rechter-commissaris is"

/-- **De bank mag het huis veilen, de energieleverancier moet op de lijst wachten**, en ook een zuiver aanvaard hebbende zoon kan pas thuis een deurwaarder krijgen als hij zelf in de procedure zat. -/
theorem art4_223_bank : Executiepoging.separatist.kan = true ∧ Executiepoging.gewoneSchuldeiser.kan = false ∧ (Executiepoging.opErfgenaam true false).kan = false ∧ Executiepoging.vonnisVragen.kan = true ∧ art4_223_beslagOpheffen true false = false := by decide

/-- Art. 4:224: kunnen andere schuldeisers van een erfgenaam zich op de goederen verhalen? Pas als de bekende schuldeisers van de nalatenschap volledig zijn voldaan. -/
@[artikel "4:224"]
def art4_224_opbrengst (goederen : Nat) (bekendeSchulden priveschulden : List Nat) : List (List Nat) := verdeelOpbrengst goederen [bekendeSchulden, priveschulden]

/-- **Vaders schuldeisers gaan voor die van zijn zoon**, hoe groot de schulden van de zoon ook zijn. -/
theorem art4_224_vaderEerst (g : Nat) (a b : List Nat) (h : g ≤ a.sum) : ((art4_224_opbrengst g a b).tail.map List.sum).sum = 0 := art3_277_leeg g a [b] h

/-- Art. 4:225 lid 1: moet de vereffenaar erfgenamen opsporen? Als niet allen bekend zijn of dat onzeker is. -/
@[artikel "4:225" 1]
def art4_225_opsporen (alleErfgenamenBekend : Bool) : Bool := !alleErfgenamenBekend

/-- Art. 4:225 lid 2: eindigt de vereffening voortijdig? Als zij begon omdat niemand beheerde, zodra alle erfgenamen het beheer aanvaarden en de kosten betalen. -/
@[artikel "4:225" 2]
def art4_225_eindigt (wegensOnbeheerd allenAanvaardenBeheer kostenVoldaan : Bool) : Bool := wegensOnbeheerd && allenAanvaardenBeheer && kostenVoldaan

/-- Wie het overschot krijgt (art. 4:226 lid 1 en 2). -/
@[artikel "4:226" 1, artikel "4:226" 2]
inductive Overschotontvanger where
  | erfgenamen
  | echtgenoot
  | staat
  /-- Eerst verdelen: ieder zijn deel, en de Staat dat van wie onbekend is of niet meewerkte. -/
  | naVerdeling
  deriving DecidableEq, Repr

/-- Hoeveel erfgenamen de goederen willen ontvangen. -/
@[artikel "4:226" 1, artikel "4:226" 2]
inductive Bereidheid where
  | allen
  | deel
  | niemand
  deriving DecidableEq, Repr

@[artikel "4:226" 1, artikel "4:226" 2]
def Bereidheid.ontvanger (b : Bereidheid) (verdeeldNaar13 : Bool) : Overschotontvanger := match b with
  | .niemand => .staat
  | .deel => .naVerdeling
  | .allen => if verdeeldNaar13 then .echtgenoot else .erfgenamen

/-- Art. 4:226 lid 3: mag de Staat de goederen zo verkopen? Registergoederen alleen in het openbaar, tenzij de kantonrechter onderhands toestaat. -/
@[artikel "4:226" 3]
def art4_226_staatVerkoopt (g : Goed) (openbaar machtiging : Bool) : Bool := !g.registergoed || openbaar || machtiging

/-- Art. 4:226 lid 4: vervalt het goed aan de Staat? Twintig jaar na het openvallen, als niemand het heeft opgeëist. -/
@[artikel "4:226" 4]
def art4_226_vervalt (opengevallen op : Dag) (opgeeist : Bool) : Bool := !opgeeist && decide (jarenLater opengevallen 20 < op)

/-- **Een onbekende neef heeft twintig jaar om zich te melden**; tot dan bewaart de Staat zijn deel, en die mag het huis alleen in het openbaar verkopen. -/
theorem art4_226_neef : art4_226_vervalt (Datum.nr ⟨2006, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) false = false ∧ art4_226_vervalt (Datum.nr ⟨2006, 1, 1⟩) (Datum.nr ⟨2026, 1, 2⟩) false = true ∧ Bereidheid.deel.ontvanger false = .naVerdeling ∧
    Bereidheid.niemand.ontvanger false = .staat ∧ Bereidheid.allen.ontvanger true = .echtgenoot ∧ art4_226_staatVerkoopt voorbeeldGrond false false = false ∧ art4_226_staatVerkoopt voorbeeldFiets false false = true ∧
    art4_225_opsporen false = true ∧ art4_225_eindigt true true false = false := by decide +kernel

/-- **Zonder klaarblijkelijke benadeling, zonder verwerping of zonder verzoek vereffent de rechtbank niet voor de schuldeisers van een erfgenaam.** -/
theorem art4_205_alleDrie (a b : Bool) : art4_205_medeVoorSchuldeisers false a b = false ∧ art4_205_medeVoorSchuldeisers a false b = false ∧ art4_205_medeVoorSchuldeisers a b false = false := by cases a <;> cases b <;> decide

/-- Is er niets anders meer te verkopen, dan gaat ook het vermaakte schilderij weg. -/
theorem art4_215_laatsteGoed : ({ nodigVoorSchulden := true, opeisbaarDoorSchuldeiser := true } : Vereffeningsverkoop).correct = true := by decide

/-- **Tijdens de vereffening gelden van titel 7 precies deze regels**: redelijkheid, zaaksvervanging, gebruik, noodzakelijk beheer en de straf op verzwijgen; niet het gezamenlijke beheer van art. 3:170 lid 2 of de regeling van art. 3:168. -/
theorem art4_222_precies : [166, 167, 168, 169, 170].map (art4_222_geldt · 1) = [true, true, false, true, true] ∧ art4_222_geldt 170 2 = false ∧ art4_222_geldt 194 2 = true := by decide

end Wetgeving.BurgerlijkWetboek
