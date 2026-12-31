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

/-- Art. 4:182 lid 2: waarvoor elke erfgenaam bij een deelbare schuld is verbonden: zijn erfdeel, tenzij zij hoofdelijk verbonden zijn. -/
@[artikel "4:182" 2]
def art4_182_verbondenVoor (schuld : Nat) (erfdelen : List Nat) (hoofdelijk : Bool) : List Nat := if hoofdelijk then erfdelen.map fun _ => schuld else evenredig schuld erfdelen

/-- **De bank kan bij een van drie kinderen maar een derde van vaders lening opeisen**, tenzij zij hoofdelijk verbonden zijn. -/
theorem art4_182_derde (s : Nat) (e : List Nat) : (art4_182_verbondenVoor s e false).sum ≤ s ∧ art4_182_verbondenVoor 9000 [1, 1, 1] false = [3000, 3000, 3000] ∧ art4_182_verbondenVoor 9000 [1, 1, 1] true = [9000, 9000, 9000] :=
  ⟨evenredig_nietMeer _ _, by decide, by decide⟩

/-- Art. 4:116: heeft een erfgenaam uit een testament dezelfde rechten en plichten als een bij versterf? Beiden zijn erfgenaam; de grond maakt geen verschil. -/
@[artikel "4:116"]
def Erfrechtsgrond.isErfgenaam : Erfrechtsgrond → Bool := fun _ => true

/-- Art. 4:183: wie goederen opvordert van iemand die ze zonder recht houdt, ook goederen die de erflater voor anderen hield. Bij de wettelijke verdeling alleen de echtgenoot. -/
@[artikel "4:183"]
def art4_183_magOpvorderen (g : Option Erfrechtsgrond) (isEchtgenoot verdeeldNaar13 houderHeeftRecht : Bool) : Bool := !houderHeeftRecht && if verdeeldNaar13 then isEchtgenoot else g.any (·.isErfgenaam)

/-- **Een vriend die tot erfgenaam is benoemd, kan de auto bij de buurman ophalen net als een zoon**; bij een wettelijke verdeling kan een kind dat niet. -/
theorem art4_183_auto (g : Erfrechtsgrond) : art4_183_magOpvorderen (some g) false false false = true ∧ art4_183_magOpvorderen (some .versterf) false true false = false ∧ art4_183_magOpvorderen none false false false = false ∧
    art4_183_magOpvorderen (some g) false false true = false := ⟨rfl, rfl, rfl, rfl⟩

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
  /-- Ontheven van een onverwachte schuld (art. 4:194a lid 2), of de schuld rust niet op hem. -/
  ontheven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:184 lid 2 en 4: moet hij deze schuld ten laste van zijn overige vermogen voldoen? Gronden b en c blijven ook na verwerping gelden. Lid 5: hetzelfde voor een last die geld kost. -/
@[artikel "4:184" 2, artikel "4:184" 4, artikel "4:184" 5]
def Erfgenaamgedrag.metEigenVermogen (e : Erfgenaamgedrag) : Bool :=
  (e.keuze == some .zuiver && !e.ontheven) || e.verhinderdVerwijtbaar || e.goederenOnttrokken || (e.vereffenaarErnstigTekort && e.keuze != some .verworpen)

/-- **Wie eerst de juwelen wegstopt en daarna verwerpt, betaalt vaders schulden toch.** Wie beneficiair aanvaardt en netjes handelt, betaalt nooit uit eigen zak. -/
theorem art4_184_juwelen : ({ keuze := some .verworpen, goederenOnttrokken := true } : Erfgenaamgedrag).metEigenVermogen = true ∧ ({ keuze := some .verworpen } : Erfgenaamgedrag).metEigenVermogen = false ∧
    ({ keuze := some .beneficiair } : Erfgenaamgedrag).metEigenVermogen = false ∧ ({ keuze := some .zuiver } : Erfgenaamgedrag).metEigenVermogen = true ∧ ({ keuze := some .zuiver, ontheven := true } : Erfgenaamgedrag).metEigenVermogen = false := by decide

/-- Art. 4:184 lid 1 en 3: hoeveel een schuldeiser in totaal kan halen: uit de nalatenschap, en van een beneficiaire erfgenaam nog wat die er al uit kreeg. -/
@[artikel "4:184" 1, artikel "4:184" 3]
def art4_184_verhaal (schuld goederenNalatenschap alUitgekeerd : Nat) (e : Erfgenaamgedrag) : Nat := if e.metEigenVermogen then schuld else min schuld (goederenNalatenschap + if e.keuze == some .beneficiair then alUitgekeerd else 0)

/-- **Beneficiair aanvaarden beschermt je geld, niet wat je al uit de erfenis kreeg.** -/
theorem art4_184_uitgekeerd : art4_184_verhaal 50000 10000 15000 { keuze := some .beneficiair } = 25000 ∧ art4_184_verhaal 50000 10000 15000 { keuze := some .zuiver } = 50000 := by decide

/-- Art. 4:14 lid 4, "onverminderd artikel 184 lid 2": hoeveel de echtgenoot van een tekort uit eigen vermogen moet bijleggen. Onderling draagt zij alle schulden, maar buiten de gevallen van art. 4:184 lid 2 blijft haar eigen vermogen buiten schot. -/
@[artikel "4:14" 4, artikel "4:184" 2]
def art4_14_lid4_uitEigenVermogen (schulden baten : Nat) (echtgenoot : Erfgenaamgedrag) : Nat := if echtgenoot.metEigenVermogen then (art4_14_draagplicht schulden).1 - baten else 0

/-- **Laat vader meer schulden dan bezit na, dan legt moeder bij als zij zuiver aanvaardde, of beneficiair aanvaardde maar spullen wegmaakte**; anders niet. De kinderen dragen onderling hoe dan ook niets. -/
theorem art4_14_lid4_tekort : art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .beneficiair } = 0 ∧ art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .beneficiair, goederenOnttrokken := true } = 20000 ∧ art4_14_lid4_uitEigenVermogen 50000 30000 { keuze := some .zuiver } = 20000 ∧ (art4_14_draagplicht 50000).2 = 0 := by decide

/-! ## De eerste drie maanden (art. 4:185) -/

/-- Art. 4:185: kan een schuldeiser nu verhaal nemen op de goederen? Drie maanden lang niet als niet alle erfgenamen zuiver hebben aanvaard, tenzij hij het ook in een faillissement kon (zoals een hypotheekhouder). De kantonrechter kan de termijn tegenover bepaalde schuldeisers verlengen (lid 3) en intussen maatregelen nemen (lid 2). -/
@[artikel "4:185" 1, artikel "4:185" 2, artikel "4:185" 3]
def art4_185_verhaalMogelijk (keuzes : List (Option Erfkeuze)) (separatist : Bool) (overleden op : Dag) (verlengdTot : Option Dag := none) : Bool :=
  keuzes.all (· == some .zuiver) || separatist || (verlengdTot.or (AlgemeneTermijnenwet.einddag overleden (.maanden 3))).any (· < op)

vereist Faillissementswet art "57" lid 1 voor art4_185_verhaalMogelijk omdat "pand- en hypotheekhouders kunnen hun recht uitoefenen alsof er geen faillissement was"

/-- **Erfgenamen krijgen drie maanden rust om te kiezen**; alleen de hypotheekbank hoeft niet te wachten, en wie zuiver aanvaardt geeft de rust op. -/
theorem art4_185_rust : let d := Datum.nr ⟨2026, 1, 13⟩
    art4_185_verhaalMogelijk [some .zuiver, none] false d (Datum.nr ⟨2026, 4, 13⟩) = false ∧ art4_185_verhaalMogelijk [some .zuiver, none] false d (Datum.nr ⟨2026, 4, 14⟩) = true ∧
    art4_185_verhaalMogelijk [none] true d d = true ∧ art4_185_verhaalMogelijk [some .zuiver, some .zuiver] false d d = true := by decide +kernel

/-! ## Boedelregister en verklaring van erfrecht (art. 4:186–4:189) -/

/-- Feiten die in het boedelregister komen, met het artikel dat het voorschrijft (art. 4:186 lid 1). -/
@[artikel "4:186" 1, artikel "4:186" 2, artikel "4:18" 1, artikel "4:185" 3, artikel "4:191" 1, artikel "4:192" 2, artikel "4:197" 1, artikel "4:206" 6, artikel "4:209" 4]
inductive Boedelregisterfeit where
  /-- Art. 4:18. -/
  | ongedaanmakingVerdeling
  /-- Art. 4:185 lid 3. -/
  | verlengingRusttermijn
  /-- Art. 4:186 lid 2 en 4:197. -/
  | betrokkenNotaris
  /-- Art. 4:191. -/
  | keuzeErfgenaam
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

/-- Art. 4:186 lid 1, 3 en 4: wie het register houdt: de griffiers, tenzij een algemene maatregel van bestuur een ander aanwijst. Die kan ook voorschrijven op welke wijze gegevens worden aangeleverd. -/
@[artikel "4:186" 3, artikel "4:186" 4]
def boedelregisterhouder (aangewezenBijAmvb : Option String) : String := aangewezenBijAmvb.getD "griffiers van de rechtbanken"

/-- Zonder zo'n aanwijzing geldt lid 1. -/
theorem art4_186_houder (a : String) : boedelregisterhouder none = "griffiers van de rechtbanken" ∧ boedelregisterhouder (some a) = a := ⟨rfl, rfl⟩

/-- Hoe iemand op een verklaring van erfrecht afging (art. 4:187). -/
@[artikel "4:187" 1, artikel "4:187" 3]
structure VertrouwenOpVerklaring where
  /-- Een notariële akte (art. 4:188). -/
  notarieel : Bool := true
  /-- Hij wist dat de inhoud niet klopte. -/
  wist : Bool := false
  /-- Hij wist het door grove nalatigheid niet. -/
  grofNalatig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:187 lid 1–3: geldt hij als te goeder trouw, en betaalt een schuldenaar dus bevrijdend? -/
@[artikel "4:187" 1, artikel "4:187" 2, artikel "4:187" 3]
def VertrouwenOpVerklaring.beschermd (v : VertrouwenOpVerklaring) : Bool := v.notarieel && !v.wist && !v.grofNalatig

/-- **De bank die op de verklaring van de notaris uitbetaalt, hoeft niet nog eens te betalen als er later een andere erfgenaam opduikt.** Gewone onoplettendheid schaadt niet, anders dan bij art. 3:11, waar al wie het had moeten weten niet te goeder trouw is. -/
theorem art4_187_bank : ({} : VertrouwenOpVerklaring).beschermd = true ∧ ({ grofNalatig := true } : VertrouwenOpVerklaring).beschermd = false ∧ ({ notarieel := false } : VertrouwenOpVerklaring).beschermd = false ∧
    ({ behoordeTeKennen := true } : Wetenschap).teGoederTrouw = false := by decide

/-- Wat een notaris in een verklaring van erfrecht vermeldt (art. 4:188 lid 1). -/
@[artikel "4:188" 1]
inductive Erfrechtverklaringsfeit where
  /-- a: wie erfgenaam is, en of hij heeft aanvaard. -/
  | erfgenamen
  /-- b: het vruchtgebruik van de echtgenoot, zijn bevoegdheden en tot wanneer hij een beroep op art. 4:29 kan doen. -/
  | vruchtgebruikEchtgenoot
  /-- c: de wettelijke verdeling, en tot wanneer zij ongedaan kan worden gemaakt. -/
  | wettelijkeVerdeling
  /-- d: aan wie het beheer is opgedragen. -/
  | beheer
  /-- e: wie executeur, bewindvoerder of vereffenaar is. -/
  | hoedanigheid
  /-- Bijvoorbeeld de legaten. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:188: is dit een verklaring van erfrecht? Een notariële akte met een of meer van de genoemde feiten. Lid 2 laat een algemene maatregel van bestuur toe. Op 30 december 2026 noemde de wetstechnische informatie van Boek 4 in het Basiswettenbestand er geen met art. 4:188 als grondslag, en zoeken op titel (erfrecht, erfrechtverklaring, nalatenschap, erfopvolging, boedelnotaris) gaf er ook geen. -/
@[artikel "4:188" 1, artikel "4:188" 2]
def art4_188_isVerklaring (notarieel : Bool) (feiten : List Erfrechtverklaringsfeit) : Bool := notarieel && feiten.any (· != .ander)

/-- Art. 4:188 lid 1 onder b en c: de tijdstippen die de notaris bij de echtgenoot vermeldt: tot wanneer hij woning en inboedel kan vragen, en tot wanneer hij de verdeling ongedaan kan maken. -/
@[artikel "4:188" 1]
def art4_188_tijdstippen (overleden : Dag) : Dag × Option Dag := (Verzorgingsrecht.woningEnInboedel.verklarenTot overleden, AlgemeneTermijnenwet.einddag overleden (.maanden 3))

/-- **Een verklaring van één feit is genoeg**; een onderhands stuk van de erfgenamen zelf is er geen. -/
theorem art4_188_eenFeit : art4_188_isVerklaring true [.beheer] = true ∧ art4_188_isVerklaring true [.ander] = false ∧ art4_188_isVerklaring false [.erfgenamen] = false ∧
    art4_188_tijdstippen (Datum.nr ⟨2026, 1, 13⟩) = (Datum.nr ⟨2026, 7, 13⟩, some (Datum.nr ⟨2026, 4, 13⟩)) := by decide +kernel

/-- Art. 4:188a: geeft de notaris een Europese erfrechtverklaring af? Op verzoek; het formulier mag in het Nederlands of in een andere officiële taal van de EU die de notaris begrijpt. -/
@[artikel "4:188a"]
def art4_188a_afgeven (verzocht nederlands andereEUTaal notarisBegrijptTaal : Bool) : Bool := verzocht && (nederlands || (andereEUTaal && notarisBegrijptTaal))

vereist Erfrechtverordening art "62" voor art4_188a_afgeven omdat "wat een Europese erfrechtverklaring is"
vereist Erfrechtverordening art "65" lid 2 voor art4_188a_afgeven omdat "het formulier waarmee de verklaring wordt aangevraagd"

/-- Een aanvraag in het Pools kan alleen bij een notaris die Pools begrijpt. -/
theorem art4_188a_pools : art4_188a_afgeven true false true false = false ∧ art4_188a_afgeven true false true true = true ∧ art4_188a_afgeven false true false true = false := by decide

/-- Art. 4:189: wie krijgt de goederen als er geen erfgenamen zijn? De Staat, onder algemene titel. -/
@[artikel "4:189"]
def art4_189_naarStaat (erfgenamen : List Erfkandidaat) : Bool := (art4_10_erfgenamen erfgenamen).isEmpty

/-- **Zonder partner, familie tot de overgrootouders en testament gaat alles naar de Staat**; een stiefkind houdt dat niet tegen, en iemand voorbij de zesde graad ook niet. -/
theorem art4_189_stiefkind : let staak (n : Nat) : Erfkandidaat := { band := .overgrootouder, weg := some .bestaatNietMeer, afstammeling := some n }
    art4_189_naarStaat [] = true ∧ art4_189_naarStaat [{ band := .kind, familierechtelijk := false }] = true ∧ art4_189_naarStaat [staak 3] = false ∧ art4_189_naarStaat [staak 4] = true := by decide

end Wetgeving.BurgerlijkWetboek
