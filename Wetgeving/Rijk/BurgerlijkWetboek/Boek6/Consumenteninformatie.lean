import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 6: overeenkomsten tussen handelaren en consumenten (art. 6:230g–6:230n, 6:230t lid 1 en 2, 6:230u, 6:230v lid 1–7 en 6:230w lid 2)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Consument, handelaar en de manier van sluiten (`Sluiting`) staan in `Overeenkomst.lean`. Hier staan het toepassingsgebied (`Consumentencontract.afdelingGeldt`), de informatie vooraf (`Contractinformatie`) en de vormeisen. De bedenktijd staat in
`Bedenktijd.lean`, financiële diensten in `FinancieleDienstOpAfstand.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Begrippen (art. 6:230g) -/

/-- Een ruimte waar een handelaar verkoopt (art. 6:230g lid 1 onder g). -/
@[artikel "6:230g" 1]
inductive Ruimte where
  /-- Een onverplaatsbare ruimte voor detailhandel. -/
  | onverplaatsbaar (permanentGebruikt : Bool)
  /-- Een verplaatsbare, zoals een marktkraam of verkoopwagen. -/
  | verplaatsbaar (gewoonlijkGebruikt : Bool)
  /-- Geen ruimte voor detailhandel, zoals de woning van de klant. -/
  | andere
  deriving DecidableEq, Repr

@[artikel "6:230g" 1]
def Ruimte.verkoopruimte : Ruimte → Bool
  | .onverplaatsbaar b | .verplaatsbaar b => b
  | .andere => false

/-- Art. 6:230g lid 1 onder h: een duurzame gegevensdrager: persoonlijk gerichte informatie, op te slaan, toegankelijk zolang dat nodig is, en ongewijzigd weer te geven. -/
@[artikel "6:230g" 1]
def art6_230g_duurzaam (persoonlijkGericht opTeSlaan toegankelijkVoorPeriode ongewijzigdWeerTeGeven : Bool) : Bool := persoonlijkGericht && opTeSlaan && toegankelijkVoorPeriode && ongewijzigdWeerTeGeven

/-- **De marktkoopman staat in zijn verkoopruimte, de verkoper aan de deur niet.** Een webpagina die de handelaar later kan aanpassen, is geen duurzame gegevensdrager; een e-mail wel. -/
theorem art6_230g_markt : (Ruimte.verplaatsbaar true).verkoopruimte = true ∧ Ruimte.andere.verkoopruimte = false ∧ art6_230g_duurzaam true true true false = false ∧ art6_230g_duurzaam true true true true = true ∧
    ({ samenAanwezig := true, inVerkoopruimte := (Ruimte.verplaatsbaar true).verkoopruimte } : Sluiting).buitenVerkoopruimte = false := by decide

/-- Waarover een consumentencontract gaat (art. 6:230g lid 1 onder c, d en i en lid 2). -/
@[artikel "6:230g" 1, artikel "6:230g" 2]
inductive Contractsoort where
  /-- Koop van een roerende zaak (art. 7:5), ook als de handelaar daarnaast diensten verricht (lid 2). -/
  | koop
  /-- Elke andere overeenkomst om een dienst te verrichten, ook een digitale dienst (onder d en y), zoals opslag in de cloud of een sociaal netwerk. -/
  | dienst
  /-- Digitale inhoud die niet op een materiële drager wordt geleverd. -/
  | digitaleInhoud
  /-- Water, gas of elektriciteit zonder vast volume, of stadsverwarming. -/
  | nutsvoorziening
  deriving DecidableEq, Repr

/-- Art. 6:230g lid 2: een contract met zaken én diensten volgt de regels van de koop, behalve die van art. 6:230s lid 4. -/
@[artikel "6:230g" 2]
def art6_230g_lid2_soort (metZaken metDiensten : Bool) : Option Contractsoort := if metZaken then some .koop else if metDiensten then some .dienst else none

/-- Wie de consument kan aanspreken als een tussenpersoon voor de handelaar optrad (art. 6:230g lid 3 en 4). Dat geldt ook voordat hij gebonden is. -/
@[artikel "6:230g" 3, artikel "6:230g" 4]
def art6_230g_aanspreekbaar (tussenpersoonInBedrijf namensOfVoorRekeningHandelaar : Bool) : List String := if tussenpersoonInBedrijf && namensOfVoorRekeningHandelaar then ["handelaar", "tussenpersoon"] else ["handelaar"]

/-- **Een keuken met montage is een koop, en de bemiddelingssite kan zich niet achter de verkoper verschuilen.** Wanneer de bedenktijd dan begint, bewijst `art6_230g_lid2_bedenktijd`. -/
theorem art6_230g_keuken : art6_230g_lid2_soort true true = some .koop ∧ art6_230g_lid2_soort false true = some .dienst ∧ (art6_230g_aanspreekbaar true true).contains "tussenpersoon" = true ∧ (art6_230g_aanspreekbaar false true).contains "tussenpersoon" = false := by decide

/-! ## Toepassingsgebied (art. 6:230h en 6:230i) -/

/-- Contracten die (deels) buiten de afdeling vallen (art. 6:230h lid 2, 4 en 5). -/
@[artikel "6:230h" 2, artikel "6:230h" 4, artikel "6:230h" 5]
inductive BijzonderContract where
  /-- b -/ | financieel
  /-- c -/ | socialeDienst
  /-- d -/ | gezondheidszorg
  /-- e -/ | gokken
  /-- f -/ | onroerendeZaak
  /-- g: nieuwbouw, ingrijpende verbouwing of verhuur van woonruimte. -/ | bouwOfWoonhuur
  /-- h -/ | pakketreis
  /-- i -/ | deeltijdgebruik
  /-- j -/ | notarieelVoorgeschreven
  /-- k: dagelijkse boodschappen, op vaste rondes aan huis gebracht. -/ | vasteRonde
  /-- l -/ | automaat
  /-- m -/ | betaaltelefoonOfEneVerbinding
  /-- Lid 4 -/ | executieverkoop
  /-- Lid 5 -/ | personenvervoer
  deriving DecidableEq, Repr

/-- Een bepaling van de afdeling, met haar artikel (na 230) en lid. -/
abbrev Consumentenregel := String × Nat

/-- Art. 6:230w lid 1: staat deze bepaling in paragraaf 6 (art. 6:230w–6:230z)? Die geldt "slechts" voor financiële producten en diensten en voor fondsvorming voor een uitvaart. -/
@[artikel "6:230w" 1]
def art6_230w_paragraaf6 (r : Consumentenregel) : Bool := ["w", "x", "y", "z"].contains r.1

/-- Art. 6:230w lid 2: de algemene bepalingen die ook voor een financieel contract gelden als het op afstand of buiten de verkoopruimte is gesloten. De ontbindingsfunctie van art. 6:230oa hoort alleen bij een contract op afstand via een online-interface. -/
@[artikel "6:230w" 2]
def art6_230w_lid2_geldt (s : Sluiting) (r : Consumentenregel) : Bool :=
  ((s.opAfstand || s.buitenVerkoopruimte) && (["g", "h", "j", "k"].contains r.1 || [("i", 1), ("i", 3), ("m", 3)].contains r)) || (s.opAfstand && s.viaOnlineInterface && r.1 == "oa")

/-- Art. 6:230h lid 2, 4 en 5: geldt deze bepaling toch voor het bijzondere contract? Bij een pakketreis blijven 6:230j, 6:230k en 6:230v lid 2, 3 en 6 over, bij personenvervoer 6:230i lid 1, 6:230j, 6:230k en 6:230v lid 2 en 3, en bij financiële
diensten paragraaf 6, met de bepalingen die art. 6:230w lid 2 daarin noemt. Alleen daarvoor telt hoe het contract is gesloten. -/
@[artikel "6:230h" 2, artikel "6:230h" 4, artikel "6:230h" 5]
def BijzonderContract.regelGeldt (b : BijzonderContract) (r : Consumentenregel) (s : Sluiting := {}) : Bool := match b with
  | .financieel => art6_230w_paragraaf6 r || art6_230w_lid2_geldt s r
  | .pakketreis => ["j", "k"].contains r.1 || [("v", 2), ("v", 3), ("v", 6)].contains r
  | .personenvervoer => ["j", "k"].contains r.1 || [("i", 1), ("v", 2), ("v", 3)].contains r
  | _ => false

/-- Wat de consument tegenover de prestatie stelt (art. 6:230h lid 1). Bedragen in centen. -/
@[artikel "6:230h" 1]
inductive Consumentenprestatie where
  /-- Onder a: hij betaalt een prijs of verbindt zich daartoe. -/
  | prijs (centen : Nat)
  /-- Onder b: hij geeft persoonsgegevens voor digitale inhoud of een digitale dienst. `alleenNodig`: de handelaar gebruikt die uitsluitend om te leveren of aan de wet te voldoen. -/
  | persoonsgegevens (digitaal alleenNodig : Bool)
  | niets
  deriving DecidableEq, Repr

/-- Een contract tussen een handelaar en een consument. -/
@[artikel "6:230h" 1, artikel "6:230h" 2, artikel "6:230h" 3]
structure Consumentencontract where
  consument : Partij := ⟨true, false⟩
  handelaar : Partij := ⟨false, true⟩
  soort : Contractsoort := .koop
  sluiting : Sluiting := {}
  prestatie : Consumentenprestatie
  /-- Lid 3: de prijs van gelijktijdig gesloten contracten over aanverwante zaken of diensten. -/
  aanverwant : Nat := 0
  bijzonder : Option BijzonderContract := none
  deriving DecidableEq, Repr

/-- Art. 6:230h lid 1: betaling, of persoonsgegevens die voor meer worden gebruikt dan nodig. -/
@[artikel "6:230h" 1]
def Consumentenprestatie.telt : Consumentenprestatie → Bool
  | .prijs _ => true
  | .persoonsgegevens d n => d && !n
  | .niets => false

/-- Art. 6:230h lid 2 onder a en lid 3: een klein contract buiten de verkoopruimte: samen met wat er tegelijk bij is gekocht ten hoogste € 50. Wie met persoonsgegevens betaalt, heeft geen "verbintenis … tot betaling", dus dan geldt deze uitzondering niet (leeskeuze). -/
@[artikel "6:230h" 2, artikel "6:230h" 3]
def Consumentencontract.kleinAanDeDeur (c : Consumentencontract) : Bool := c.sluiting.buitenVerkoopruimte && match c.prestatie with
  | .prijs p => decide (p + c.aanverwant ≤ 5000)
  | _ => false

/-- Art. 6:230h: geldt deze regel van de afdeling voor dit contract? Voor een gewoon contract geldt paragraaf 6 niet (art. 6:230w lid 1). -/
@[artikel "6:230h" 1, artikel "6:230h" 2, artikel "6:230h" 4, artikel "6:230h" 5, artikel "6:230w" 1]
def Consumentencontract.regelGeldt (c : Consumentencontract) (r : Consumentenregel) : Bool :=
  c.consument.consument && c.handelaar.inBeroepOfBedrijf && c.prestatie.telt && !c.kleinAanDeDeur && match c.bijzonder with
    | some b => b.regelGeldt r c.sluiting
    | none => !art6_230w_paragraaf6 r

/-- **Een gratis app die je gegevens verkoopt, valt onder de consumentenregels; een gratis app die alleen je mailadres nodig heeft om te werken niet.** -/
theorem art6_230h_gratisApp (r : Consumentenregel) (h : art6_230w_paragraaf6 r = false) : ({ soort := .digitaleInhoud, prestatie := .persoonsgegevens true false } : Consumentencontract).regelGeldt r = true ∧ ({ soort := .digitaleInhoud, prestatie := .persoonsgegevens true true } : Consumentencontract).regelGeldt r = false := by
  constructor
  · simp [Consumentencontract.regelGeldt, Consumentencontract.kleinAanDeDeur, Consumentenprestatie.telt, Partij.consument, h]
  · rfl

/-- **Aan de deur geldt de grens van € 50 voor alles samen.** Twee dingen van € 30 tegelijk vallen dus onder de regels. In een webwinkel bestaat die grens niet. -/
theorem art6_230h_vijftig : let deur : Sluiting := { samenAanwezig := true }
    ({ sluiting := deur, prestatie := .prijs 3000 } : Consumentencontract).regelGeldt ("o", 1) = false ∧ ({ sluiting := deur, prestatie := .prijs 3000, aanverwant := 3000 } : Consumentencontract).regelGeldt ("o", 1) = true ∧
    ({ sluiting := { afstandssysteem := true, opAfstandGesloten := true }, prestatie := .prijs 500 } : Consumentencontract).regelGeldt ("o", 1) = true := by decide

/-- **Een treinkaartje kun je niet binnen veertien dagen terugsturen, maar de bestelknop moet wel duidelijk zijn** en een toeslag voor je bankpas is begrensd. Bij een pakketreis is dat net zo. -/
theorem art6_230h_trein (b : BijzonderContract) (h : b = .personenvervoer ∨ b = .pakketreis) : b.regelGeldt ("o", 1) = false ∧ b.regelGeldt ("v", 3) = true ∧ b.regelGeldt ("k", 1) = true ∧ b.regelGeldt ("m", 1) = false := by
  rcases h with h | h <;> subst h <;> decide

/-- **Een online verzekering met een vooraf aangevinkte extra dekking valt gewoon onder art. 6:230j, een lening die op het bankkantoor is getekend niet.** Voor een financieel contract gelden paragraaf 6 en wat art. 6:230w lid 2 noemt, dus niet de gewone bedenktijd (6:230o).
Voor een gewoon contract geldt juist paragraaf 6 niet. -/
theorem art6_230h_financieel (r : Consumentenregel) (s : Sluiting) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true, viaOnlineInterface := true }; let kantoor : Sluiting := { samenAanwezig := true, inVerkoopruimte := true }
    let polis (s : Sluiting) (b : Option BijzonderContract) : Consumentencontract := { soort := .dienst, sluiting := s, prestatie := .prijs 10000, bijzonder := b }
    BijzonderContract.financieel.regelGeldt r s = (art6_230w_paragraaf6 r || art6_230w_lid2_geldt s r) ∧
    (polis web (some .financieel)).regelGeldt ("j", 1) = true ∧ (polis kantoor (some .financieel)).regelGeldt ("j", 1) = false ∧ (polis { samenAanwezig := true } (some .financieel)).regelGeldt ("j", 1) = true ∧ (polis web (some .financieel)).regelGeldt ("o", 1) = false ∧
    ["w", "x", "y", "z"].map (fun a => ((polis web (some .financieel)).regelGeldt (a, 1), (polis web none).regelGeldt (a, 1))) = [(true, false), (true, false), (true, false), (true, false)] := ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- **Zorg, gokken, een huis, een automaat: daar geldt van de afdeling niets**, hoe het contract ook is gesloten. Alleen voor financiële diensten, pakketreizen en personenvervoer blijft iets over. -/
theorem art6_230h_nietsOver (b : BijzonderContract) (r : Consumentenregel) (s : Sluiting) (hf : b ≠ .financieel) (hp : b ≠ .pakketreis) (hv : b ≠ .personenvervoer) : b.regelGeldt r s = false := by cases b <;> first | rfl | contradiction

/-- **Wie niets geeft, krijgt ook geen bedenktijd; wie aan de deur met zijn gegevens betaalt wel**: de grens van € 50 gaat over betalen in geld. -/
theorem art6_230h_nietsOfGegevens : let c (p : Consumentenprestatie) : Consumentencontract := { soort := .digitaleInhoud, sluiting := { samenAanwezig := true }, prestatie := p }
    (c .niets).regelGeldt ("o", 1) = false ∧ (c (.persoonsgegevens true false)).regelGeldt ("o", 1) = true ∧ (c (.persoonsgegevens false false)).regelGeldt ("o", 1) = false := by decide

/-- Art. 6:230i lid 1: een beding dat ten nadele van de consument van de afdeling afwijkt, werkt niet. -/
@[artikel "6:230i" 1]
def art6_230i_afwijkingWerkt (nadeligVoorConsument : Bool) : Bool := !nadeligVoorConsument

/-- Art. 6:230i lid 3: een bepaling geldt niet voor zover het contract door art. 3 lid 2 van de richtlijn consumentenrechten buiten het bereik daarvan ligt. -/
@[artikel "6:230i" 3]
def art6_230i_lid3_reguleert (regelGeldt uitgezonderdRichtlijn : Bool) : Bool := regelGeldt && !uitgezonderdRichtlijn

/-- Art. 6:230i lid 4: botsen twee informatieplichten naar inhoud of wijze, dan wint die van deze afdeling. Botsen zij niet, dan gelden beide. -/
@[artikel "6:230i" 4]
def art6_230i_lid4_plichten {α : Type} (dezeAfdeling andere : α) (strijd : Bool) : List α := if strijd then [dezeAfdeling] else [dezeAfdeling, andere]

/-- **"U heeft slechts zeven dagen bedenktijd" werkt niet, "dertig dagen" wel.** Naast deze regels blijft art. 3:15d gelden, zolang er geen strijd is. -/
theorem art6_230i_dertigDagen : art6_230i_afwijkingWerkt (decide (7 < 14)) = false ∧ art6_230i_afwijkingWerkt (decide (30 < 14)) = true ∧ art6_230i_lid4_plichten "6:230m" "3:15d" false = ["6:230m", "3:15d"] ∧ art6_230i_lid4_plichten "6:230m" "3:15d" true = ["6:230m"] ∧
    art6_230i_lid3_reguleert true true = false := by decide

/-! ## Extra betalingen en toeslagen (art. 6:230j en 6:230k) -/

/-- Hoe de consument met een extra betaling instemde (art. 6:230j). -/
@[artikel "6:230j"]
inductive Instemming where
  | uitdrukkelijk
  /-- Een vooraf aangevinkte optie die hij had moeten afwijzen. -/
  | vooraangevinkt
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:230j: is hij gebonden aan een aanvullende betaling voor iets dat niet de kern van de prestatie is? -/
@[artikel "6:230j"]
def Instemming.gebonden (i : Instemming) : Bool := i == .uitdrukkelijk

/-- Art. 6:230k: wat de handelaar hoogstens mag vragen voor een betaalmiddel (lid 1: zijn eigen kosten) en voor bellen over het contract (lid 2: het basistarief). Een ministeriële regeling kan de samenstelling en hoogte van het basistarief nader regelen (lid 2, tweede zin); niet gezocht. -/
@[artikel "6:230k" 1, artikel "6:230k" 2]
def art6_230k_toegestaan (gevraagd kostenOfBasistarief : Nat) : Nat := min gevraagd kostenOfBasistarief

/-- **Een verzekering die al was aangevinkt, hoeft de klant niet te betalen, en aan een pintoeslag verdient de winkel niets.** -/
theorem art6_230j_verzekering (g k : Nat) : Instemming.vooraangevinkt.gebonden = false ∧ Instemming.uitdrukkelijk.gebonden = true ∧ art6_230k_toegestaan g k ≤ k := ⟨rfl, rfl, Nat.min_le_right g k⟩

/-! ## Informatie vooraf (art. 6:230l–6:230n) -/

/-- Wat een handelaar vooraf vertelt. De onderdelen van art. 6:230m lid 1 (a–z) en van art. 6:230l (a–n) staan in `letterM` en `letterL`. -/
@[artikel "6:230l", artikel "6:230m" 1]
inductive Contractinformatie where
  | kenmerken | identiteit | adresEnContact | klachtadres | prijs | communicatiekosten | uitvoering
  | ontbindingsrecht | terugzendkosten | vergoedingBijOntbinding | geenOntbindingsrecht
  | conformiteitZaak | serviceEnGarantie | gedragscodes | duurEnOpzegging | minimumduur | waarborgsom
  | functionaliteit | compatibiliteit | geschilbeslechting | gepersonaliseerdePrijs | duurzaamheidsgarantie
  | conformiteitDigitaal | softwareUpdates | repareerbaarheidsscore | reserveonderdelen
  deriving DecidableEq, Repr

/-- Alle onderdelen, op de volgorde van art. 6:230m lid 1. -/
def Contractinformatie.alle : List Contractinformatie :=
  [.kenmerken, .identiteit, .adresEnContact, .klachtadres, .prijs, .communicatiekosten, .uitvoering, .ontbindingsrecht, .terugzendkosten, .vergoedingBijOntbinding, .geenOntbindingsrecht, .conformiteitZaak, .serviceEnGarantie, .gedragscodes, .duurEnOpzegging, .minimumduur,
   .waarborgsom, .functionaliteit, .compatibiliteit, .geschilbeslechting, .gepersonaliseerdePrijs, .duurzaamheidsgarantie, .conformiteitDigitaal, .softwareUpdates, .repareerbaarheidsscore, .reserveonderdelen]

/-- Het onderdeel van art. 6:230m lid 1, voor op afstand en buiten de verkoopruimte. -/
@[artikel "6:230m" 1]
def Contractinformatie.letterM : Contractinformatie → String
  | .kenmerken => "a" | .identiteit => "b" | .adresEnContact => "c" | .klachtadres => "d" | .prijs => "e" | .communicatiekosten => "f" | .uitvoering => "g" | .ontbindingsrecht => "h" | .terugzendkosten => "i" | .vergoedingBijOntbinding => "j"
  | .geenOntbindingsrecht => "k" | .conformiteitZaak => "l" | .serviceEnGarantie => "m" | .gedragscodes => "n" | .duurEnOpzegging => "o" | .minimumduur => "p" | .waarborgsom => "q" | .functionaliteit => "r" | .compatibiliteit => "s" | .geschilbeslechting => "t"
  | .gepersonaliseerdePrijs => "u" | .duurzaamheidsgarantie => "v" | .conformiteitDigitaal => "w" | .softwareUpdates => "x" | .repareerbaarheidsscore => "y" | .reserveonderdelen => "z"

/-- Het onderdeel van art. 6:230l, voor een gewone aankoop in de winkel; `none`: daar niet nodig. -/
@[artikel "6:230l"]
def Contractinformatie.letterL : Contractinformatie → Option String
  | .kenmerken => some "a" | .identiteit | .adresEnContact => some "b" | .prijs => some "c" | .uitvoering => some "d" | .conformiteitZaak => some "e" | .duurEnOpzegging => some "f" | .functionaliteit => some "g" | .compatibiliteit => some "h"
  | .duurzaamheidsgarantie => some "i" | .conformiteitDigitaal => some "j" | .serviceEnGarantie => some "k" | .softwareUpdates => some "l" | .repareerbaarheidsscore => some "m" | .reserveonderdelen => some "n"
  | _ => none

/-- Onderdelen zonder voorbehoud. De andere gelden "voor zover van toepassing", of alleen als het contract over een zaak, digitale inhoud of een ontbindingsrecht gaat. Leeskeuze: de herinnering aan de conformiteit van zaken (l) en digitale inhoud (w) hoort
alleen bij zulke contracten, al zegt de tekst dat niet. Hetzelfde geldt in de winkel voor art. 6:230l onder e en j. Of h of k geldt, hangt af van het contract, maar een van beide geldt altijd: dat eist `Contractinformatie.ontbindingGenoemd`. -/
@[artikel "6:230m" 1]
def Contractinformatie.altijd (i : Contractinformatie) : Bool := [Contractinformatie.kenmerken, .identiteit, .adresEnContact, .prijs, .uitvoering].contains i

/-- Wat er vooraf is verteld. -/
@[artikel "6:230l", artikel "6:230m" 1, artikel "6:230n" 4]
structure Informatieverstrekking where
  /-- De onderdelen die in dit geval van toepassing zijn, naast de vaste. Op afstand en buiten de verkoopruimte hoort daar altijd het ontbindingsrecht (h) of het ontbreken daarvan (k) bij. -/
  vanToepassing : List Contractinformatie := []
  gegeven : List Contractinformatie
  /-- Duidelijk en begrijpelijk, en voordat de consument gebonden is, ook aan zijn aanbod. -/
  duidelijkEnVooraf : Bool := true
  /-- Art. 6:230l: dit bleek al duidelijk uit de context. Voor op afstand en buiten de verkoopruimte telt dat niet. -/
  uitContext : List Contractinformatie := []
  /-- Art. 6:230n lid 3: van welk onderdeel de bijkomende kosten zijn opgegeven: e (zoals verzendkosten) of i (terugzenden). Alleen de prijs noemen is niet genoeg. -/
  bijkomendOpgegeven : List Contractinformatie := []
  deriving DecidableEq, Repr

/-- Moest dit onderdeel worden gegeven? -/
@[artikel "6:230l", artikel "6:230m" 1]
def Informatieverstrekking.nodig (v : Informatieverstrekking) (s : Sluiting) (i : Contractinformatie) : Bool :=
  if s.opAfstand || s.buitenVerkoopruimte then i.altijd || v.vanToepassing.contains i
  else i.letterL.isSome && (i == .kenmerken || i == .identiteit || i == .adresEnContact || i == .prijs || v.vanToepassing.contains i) && !v.uitContext.contains i

/-- Art. 6:230m lid 1 onder h en k: is er iets over ontbinding gezegd? Op afstand en buiten de verkoopruimte is er altijd een ontbindingsrecht (h) of juist niet (k), dus een van beide hoort er altijd bij, wat `vanToepassing` ook zegt. In de winkel niet. -/
@[artikel "6:230m" 1]
def Contractinformatie.ontbindingGenoemd (s : Sluiting) (gegeven : List Contractinformatie) : Bool :=
  !(s.opAfstand || s.buitenVerkoopruimte) || gegeven.contains .ontbindingsrecht || gegeven.contains .geenOntbindingsrecht

/-- Art. 6:230l en 6:230m lid 1: is er genoeg verteld? Op afstand en buiten de verkoopruimte moet de handelaar dat bewijzen: art. 6:230n lid 4 gaat over "de in deze paragraaf genoemde informatie", en dat is paragraaf 3. De winkel van art. 6:230l staat in
paragraaf 2; daar telt `handelaarBewijst` niet, en volgt de bewijslast niet uit deze afdeling.
Dit veronderstelt dat art. 6:230l of 6:230m voor het contract geldt; dat zegt `Consumentencontract.regelGeldt`. Voor een klus aan de deur van € 40, een treinkaartje of een verzekering geldt art. 6:230m lid 1 niet (art. 6:230h lid 2 en 5). -/
@[artikel "6:230l", artikel "6:230m" 1, artikel "6:230n" 4]
def Informatieverstrekking.voldoet (v : Informatieverstrekking) (s : Sluiting) (handelaarBewijst : Bool := true) : Bool := v.duidelijkEnVooraf && (handelaarBewijst || !(s.opAfstand || s.buitenVerkoopruimte)) && Contractinformatie.ontbindingGenoemd s v.gegeven &&
  Contractinformatie.alle.all fun i => !v.nodig s i || v.gegeven.contains i

/-- **De lijst voor de webwinkel is compleet: 26 onderdelen, van a tot en met z; die voor de winkel gaat van a tot en met n.** -/
theorem art6_230m_compleet : Contractinformatie.alle.map (·.letterM) = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z"] ∧
    (Contractinformatie.alle.filterMap (·.letterL)).eraseDups.length = 14 ∧ ∀ i : Contractinformatie, Contractinformatie.alle.contains i = true := by refine ⟨by decide, by decide +kernel, fun i => by cases i <;> decide⟩

/-- **In de winkel mag de klant zelf om zich heen kijken, op internet niet.** Wat in de winkel uit de context blijkt, moet in de webwinkel toch worden verteld. En alleen de webwinkel en de verkoper aan de deur moeten volgens art. 6:230n lid 4 bewijzen dat zij dat deden. -/
theorem art6_230l_context : let v : Informatieverstrekking := { gegeven := [], uitContext := [.kenmerken, .identiteit, .adresEnContact, .prijs] }
    v.voldoet { samenAanwezig := true, inVerkoopruimte := true } = true ∧ v.voldoet { afstandssysteem := true, opAfstandGesloten := true } = false ∧ v.voldoet { samenAanwezig := true, inVerkoopruimte := true } false = true ∧
    let volledig : Informatieverstrekking := { gegeven := Contractinformatie.alle }
    volledig.voldoet { afstandssysteem := true, opAfstandGesloten := true } true = true ∧ volledig.voldoet { afstandssysteem := true, opAfstandGesloten := true } false = false ∧ volledig.voldoet { samenAanwezig := true } false = false := by decide

/-- **Een webwinkel die niets over de bedenktijd zegt, informeert niet goed als art. 6:230m voor het contract geldt**: is er een, dan meldt hij dat, en is er geen, zoals bij maatwerk, dan ook (art. 6:230m lid 1 onder h en k). Zeggen dat er geen bedenktijd is terwijl die er wel is, helpt niet. In de winkel hoeft dit niet, en art. 6:230m
geldt niet voor een klus aan de deur van € 40, een treinkaartje of een verzekering. -/
theorem art6_230m_ontbindingGenoemd : let vast := Contractinformatie.alle.filter (·.altijd); let v (van erbij : List Contractinformatie) : Informatieverstrekking := { vanToepassing := van, gegeven := vast ++ erbij }; let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    (v [] []).voldoet web = false ∧ (v [] []).voldoet { samenAanwezig := true } = false ∧ (v [.ontbindingsrecht] [.ontbindingsrecht]).voldoet web = true ∧ (v [.geenOntbindingsrecht] [.geenOntbindingsrecht]).voldoet web = true ∧
    (v [.ontbindingsrecht] [.geenOntbindingsrecht]).voldoet web = false ∧ (v [] []).voldoet { samenAanwezig := true, inVerkoopruimte := true } = true ∧
    let geldt (s : Sluiting) (p : Nat) (b : Option BijzonderContract) := ({ soort := .dienst, sluiting := s, prestatie := .prijs p, bijzonder := b } : Consumentencontract).regelGeldt ("m", 1)
    geldt web 4000 none = true ∧ geldt { samenAanwezig := true } 4000 none = false ∧ geldt web 4000 (some .personenvervoer) = false ∧ geldt web 4000 (some .financieel) = false := by decide

/-- Art. 6:230m lid 2: bij een openbare veiling mogen voor b, c en d de gegevens van de veilingmeester worden gegeven. -/
@[artikel "6:230m" 2]
def art6_230m_lid2_veilingmeester (openbareVeiling : Bool) (i : Contractinformatie) : Bool := openbareVeiling && ["b", "c", "d"].contains i.letterM

/-- Wat de aanbieder van een onlinemarktplaats zelf vertelt (art. 6:230m lid 3). -/
@[artikel "6:230m" 3]
inductive Marktplaatsinformatie where
  /-- a: hoe de zoekresultaten worden gerangschikt. -/ | rangschikking
  /-- b: of de verkoper een handelaar is, volgens diens eigen verklaring. -/ | verkoperIsHandelaar
  /-- c: dat het consumentenrecht niet geldt. -/ | geenConsumentenrecht
  /-- d: wie van beiden welke verplichting heeft. -/ | verdeling
  deriving DecidableEq, Repr

@[artikel "6:230m" 3]
def Marktplaatsinformatie.verplicht (verkoperIsHandelaar verplichtingenVerdeeld : Bool) : Marktplaatsinformatie → Bool
  | .rangschikking | .verkoperIsHandelaar => true
  | .geenConsumentenrecht => !verkoperIsHandelaar
  | .verdeling => verplichtingenVerdeeld

/-- Hoe de aanbieder van een onlinemarktplaats die informatie geeft (art. 6:230m lid 3, aanhef en onder a). -/
@[artikel "6:230m" 3]
structure Marktplaatsverstrekking where
  gegeven : List Marktplaatsinformatie
  /-- Voordat de consument aan de overeenkomst of een aanbod is gebonden. -/
  voorBinding : Bool := true
  duidelijkEnBegrijpelijk : Bool := true
  /-- Op een wijze die passend is voor communicatie op afstand. -/
  passendOpAfstand : Bool := true
  /-- Onder a: de uitleg over de rangschikking staat in een specifieke afdeling van de online-interface. -/
  eigenAfdeling : Bool := true
  /-- Onder a: die afdeling is rechtstreeks en gemakkelijk toegankelijk vanaf de pagina met de aanbiedingen. -/
  rechtstreeksToegankelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230m lid 3: heeft de marktplaats de consument goed ingelicht? De plicht geldt bij een overeenkomst op afstand. -/
@[artikel "6:230m" 3]
def Marktplaatsverstrekking.voldoet (m : Marktplaatsverstrekking) (s : Sluiting) (verkoperIsHandelaar verplichtingenVerdeeld : Bool) : Bool :=
  !s.opAfstand || (m.voorBinding && m.duidelijkEnBegrijpelijk && m.passendOpAfstand && m.eigenAfdeling && m.rechtstreeksToegankelijk &&
    [Marktplaatsinformatie.rangschikking, .verkoperIsHandelaar, .geenConsumentenrecht, .verdeling].all fun i => !i.verplicht verkoperIsHandelaar verplichtingenVerdeeld || m.gegeven.contains i)

/-- **Een platform legt altijd uit hoe het de zoekresultaten rangschikt, op een eigen pagina die je vanaf de aanbiedingen meteen vindt**, en of de verkoper een handelaar is. In de algemene voorwaarden wegstoppen of pas na de bestelling vertellen telt niet. -/
theorem art6_230m_lid3_wijze (a b c d e : Bool) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    (Marktplaatsverstrekking.mk [.rangschikking, .verkoperIsHandelaar] a b c d e).voldoet web true false = (a && b && c && d && e) ∧
    ({ gegeven := [.verkoperIsHandelaar] } : Marktplaatsverstrekking).voldoet web true false = false ∧ ({ gegeven := [.rangschikking] } : Marktplaatsverstrekking).voldoet web true false = false ∧
    ({ gegeven := [.rangschikking, .verkoperIsHandelaar] } : Marktplaatsverstrekking).voldoet web false false = false ∧ ({ gegeven := [.rangschikking, .verkoperIsHandelaar, .geenConsumentenrecht] } : Marktplaatsverstrekking).voldoet web false false = true ∧
    ({ gegeven := [.rangschikking, .verkoperIsHandelaar] } : Marktplaatsverstrekking).voldoet web true true = false ∧ ({ gegeven := [.rangschikking, .verkoperIsHandelaar, .verdeling] } : Marktplaatsverstrekking).voldoet web true true = true ∧
    ({ gegeven := [] } : Marktplaatsverstrekking).voldoet { samenAanwezig := true } true true = true := by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- **Koop je op een platform van een particulier, dan moet het platform zeggen dat je geen bedenktijd hebt.** Het contract zelf valt dan ook echt buiten de afdeling. -/
theorem art6_230m_lid3_particulier (d : Bool) (r : Consumentenregel) (p : Nat) : Marktplaatsinformatie.geenConsumentenrecht.verplicht false d = true ∧ Marktplaatsinformatie.geenConsumentenrecht.verplicht true d = false ∧
    ({ handelaar := ⟨true, false⟩, prestatie := .prijs p } : Consumentencontract).regelGeldt r = false ∧ art6_230m_lid2_veilingmeester true .identiteit = true ∧ art6_230m_lid2_veilingmeester true .prijs = false := by
  refine ⟨rfl, rfl, ?_, by decide, by decide⟩
  simp [Consumentencontract.regelGeldt]

/-- Art. 6:230n lid 1: voor h, i en j is de ingevulde modelinstructie van bijlage I, deel A, bij de richtlijn genoeg. -/
@[artikel "6:230n" 1]
def art6_230n_lid1_model : List Contractinformatie := [.ontbindingsrecht, .terugzendkosten, .vergoedingBijOntbinding]

/-- Art. 6:230n lid 2: geldt een gewijzigd gegeven? De informatie hoort bij het contract en verandert alleen als partijen dat uitdrukkelijk afspreken. -/
@[artikel "6:230n" 2]
def art6_230n_lid2_geldt {α : Type} (verstrekt gewijzigd : α) (uitdrukkelijkOvereengekomen : Bool) : α := if uitdrukkelijkOvereengekomen then gewijzigd else verstrekt

/-- Zijn de bijkomende kosten van dit onderdeel (art. 6:230m lid 1 onder e of i) niet opgegeven? -/
@[artikel "6:230n" 3]
def Informatieverstrekking.kostenVerzwegen (v : Informatieverstrekking) (onder : Contractinformatie) : Bool := (onder == .prijs || onder == .terugzendkosten) && !v.bijkomendOpgegeven.contains onder

/-- Het contract zoals het zou zijn als de consument deze kosten ook moest betalen. -/
@[artikel "6:230h" 2]
def Consumentencontract.metKosten (c : Consumentencontract) (kosten : Nat) : Consumentencontract := match c.prestatie with
  | .prijs p => { c with prestatie := .prijs (p + kosten) }
  | _ => c

/-- Art. 6:230n lid 3: bijkomende kosten (onder e en i) die niet zijn opgegeven, hoeft de consument niet te betalen. Of de prijs zelf is genoemd, telt daarvoor niet. Voor andere onderdelen zegt lid 3 niets,
en ook niet voor een koop in de winkel: onder e en i van art. 6:230m lid 1 gaan over contracten op afstand en buiten de verkoopruimte. De afdeling moet gelden, dus ook niet voor een contract aan de deur van ten hoogste € 50 (art. 6:230h lid 2 onder a).
Leeskeuze: kosten onder e tellen voor die grens mee, want zij gaat over "de verbintenis van de consument tot betaling", en wie de kosten vordert, stelt dat zij daarbij horen. Andere lezing: alleen de afgesproken prijs telt. Kosten van terugzenden horen niet bij die verbintenis.
Voor bezorgkosten bij een consumentenkoop geldt art. 7:13, ook in de winkel en onder die grens. -/
@[artikel "6:230n" 3]
def Informatieverstrekking.bijkomendeKosten (v : Informatieverstrekking) (c : Consumentencontract) (onder : Contractinformatie) (kosten : Nat) : Nat :=
  if (if onder == .prijs then c.metKosten kosten else c).regelGeldt ("n", 3) && (c.sluiting.opAfstand || c.sluiting.buitenVerkoopruimte) && v.kostenVerzwegen onder then 0 else kosten

/-- **Verzendkosten die pas bij de deur blijken, betaal je niet, ook al stond de prijs er wel.** Voor verzwegen kosten van terugzenden geldt hetzelfde, en een levertijd van drie dagen wordt niet stilletjes drie weken. Voor een koop in de winkel zegt art. 6:230n lid 3 niets, en voor een klus aan de deur
van € 40 met € 10 voorrijkosten ook niet. Komt het samen boven € 50, zoals met € 20, dan wel: verzwegen voorrijkosten zijn dan niet verschuldigd. -/
theorem art6_230n_verzendkosten (k : Nat) (d d' : String) : let c (s : Sluiting) (p : Nat) : Consumentencontract := { soort := .dienst, sluiting := s, prestatie := .prijs p }; let web := c { afstandssysteem := true, opAfstandGesloten := true } 4000; let deur (p : Nat) := c { samenAanwezig := true } p
    let v (opgegeven : List Contractinformatie) : Informatieverstrekking := { gegeven := [.prijs], bijkomendOpgegeven := opgegeven }
    (v []).bijkomendeKosten web .prijs k = 0 ∧ (v []).bijkomendeKosten (deur 5001) .prijs k = 0 ∧ ((v []).bijkomendeKosten (deur 4000) .prijs 1000 = 1000 ∧ (v []).bijkomendeKosten (deur 4000) .prijs 1001 = 0 ∧ (v []).bijkomendeKosten (deur 4000) .prijs 2000 = 0 ∧ (v []).bijkomendeKosten (deur 4000) .terugzendkosten 2000 = 2000) ∧ (v [.prijs]).bijkomendeKosten web .prijs k = k ∧ (v [.prijs]).bijkomendeKosten web .terugzendkosten k = 0 ∧ (v [.terugzendkosten]).bijkomendeKosten web .terugzendkosten k = k ∧
    (v []).bijkomendeKosten web .communicatiekosten k = k ∧ (v []).bijkomendeKosten (c { samenAanwezig := true, inVerkoopruimte := true } 10000) .prijs k = k ∧ art6_230n_lid2_geldt d d' false = d ∧
    art6_230n_lid1_model.map (·.letterM) = ["h", "i", "j"] := by
  refine ⟨rfl, ?_, by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
  have h : ¬ 5001 + k ≤ 5000 := Nat.not_le.2 (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5001 k))
  simp [Informatieverstrekking.bijkomendeKosten, Informatieverstrekking.kostenVerzwegen, Consumentencontract.metKosten, Consumentencontract.regelGeldt, Consumentencontract.kleinAanDeDeur, Consumentenprestatie.telt, Partij.consument, art6_230w_paragraaf6, Sluiting.buitenVerkoopruimte, h]

/-- **Wie zijn adres of zijn prijs weglaat, schendt twee regels**: deze plicht (art. 6:230m) en het verbod op misleidende omissies (art. 6:193f onder b). Het gevolg verschilt: door de omissie is het contract vernietigbaar als het daardoor tot stand kwam
(art. 6:193j lid 3); deze afdeling zegt alleen dat bijkomende kosten die niet zijn opgegeven, niet verschuldigd zijn (art. 6:230n lid 3). -/
theorem art6_230m_metOmissie (p : Partij) (h : p.inBeroepOfBedrijf = true) (k : Nat) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    let zonder (i : Contractinformatie) : Informatieverstrekking := { gegeven := [Contractinformatie.kenmerken, .identiteit, .adresEnContact, .prijs, .uitvoering, .ontbindingsrecht].erase i }
    let omissie : Handelspraktijk := { van := p, grond := .omissie .weggelaten (BijzondereInformatie.overeenkomstOpAfstand true).essentieel true }
    (zonder .adresEnContact).voldoet web = false ∧ (zonder .prijs).voldoet web = false ∧ (zonder .klachtadres).voldoet web = true ∧
    (zonder .prijs).bijkomendeKosten { sluiting := web, prestatie := .prijs 10000 } .prijs k = 0 ∧ omissie.overeenkomst true = .vernietigbaar ∧ omissie.overeenkomst false = .geldig ∧ omissie.onrechtmatig = true := by
  refine ⟨by decide, by decide, by decide, rfl, ?_, ?_, ?_⟩ <;>
    simp [Handelspraktijk.overeenkomst, Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, h, Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Informatielot.misleidendeOmissie, BijzondereInformatie.essentieel]

/-! ## Vorm en bestelknop (art. 6:230t lid 1 en 2, 6:230u en 6:230v lid 1–7) -/

/-- Waarop iets aan de consument is gegeven. -/
@[artikel "6:230t" 1, artikel "6:230t" 2, artikel "6:230v" 7]
inductive Drager where
  | papier
  /-- Een andere duurzame gegevensdrager. `consumentStemtIn`: hij stemde daarmee in. -/
  | andereDuurzame (consumentStemtIn : Bool)
  /-- Vluchtig, zoals een telefoongesprek of een gewone webpagina. -/
  | nietDuurzaam
  deriving DecidableEq, Repr

/-- Art. 6:230t lid 1 en 2 en 6:230v lid 1 en 7: is de drager goed? Buiten de verkoopruimte papier, of iets anders duurzaams als de consument instemt: voor de informatie vooraf en voor het afschrift of de bevestiging. Op afstand mag de informatie op een
passende wijze, maar de bevestiging moet duurzaam zijn. -/
@[artikel "6:230t" 1, artikel "6:230t" 2, artikel "6:230v" 1, artikel "6:230v" 7]
def Drager.voldoet (d : Drager) (buitenVerkoopruimte bevestiging : Bool) : Bool := match d with
  | .papier => true
  | .andereDuurzame i => !buitenVerkoopruimte || i
  | .nietDuurzaam => !buitenVerkoopruimte && !bevestiging

/-- Art. 6:230v lid 1: is de informatie bij een koop op afstand goed gegeven? Op een wijze die past bij het communicatiemiddel en in duidelijke en begrijpelijke taal; staat zij op een duurzame gegevensdrager, dan ook leesbaar. -/
@[artikel "6:230v" 1]
def art6_230v_lid1_voldoet (d : Drager) (passendVoorMiddel duidelijkeTaal leesbaar : Bool) : Bool := d.voldoet false false && passendVoorMiddel && duidelijkeTaal && (d == .nietDuurzaam || leesbaar)

/-- Art. 6:230t lid 1: is de informatie buiten de verkoopruimte goed gegeven? Op de juiste drager, in duidelijke en begrijpelijke taal en altijd leesbaar. -/
@[artikel "6:230t" 1]
def art6_230t_lid1_voldoet (d : Drager) (duidelijkeTaal leesbaar : Bool) : Bool := d.voldoet true false && duidelijkeTaal && leesbaar

/-- Wat de consument buiten de verkoopruimte van het gesloten contract krijgt (art. 6:230t lid 2). -/
@[artikel "6:230t" 2]
inductive Contractstuk where
  | afschriftOndertekend
  | bevestiging
  deriving DecidableEq, Repr

/-- Art. 6:230t lid 2: is het contract goed op schrift gegeven? Een afschrift van de ondertekende overeenkomst of een bevestiging (`none`: geen van beide), op papier, of als de consument instemt op een andere duurzame drager.
`afstandBevestigd`: of daarin ook zijn toestemming en zijn afstand van de bedenktijd staan (art. 6:230p onder g); `none` als die er niet zijn. -/
@[artikel "6:230t" 2]
def art6_230t_lid2_voldoet (d : Drager) (stuk : Option Contractstuk) (afstandBevestigd : Option Bool := none) : Bool := d.voldoet true true && stuk.isSome && afstandBevestigd.getD true

/-- **Aan de deur krijgt de klant een afschrift of een bevestiging mee, op papier.** Kocht hij een download die meteen begint, dan staat ook daarin dat hij van zijn bedenktijd afziet. -/
theorem art6_230t_lid2_afschrift (s : Contractstuk) (i : Bool) : art6_230t_lid2_voldoet .papier (some s) = true ∧ art6_230t_lid2_voldoet .papier none = false ∧ art6_230t_lid2_voldoet (.andereDuurzame i) (some s) = i ∧ art6_230t_lid2_voldoet .nietDuurzaam (some s) = false ∧
    art6_230t_lid2_voldoet .papier (some s) (some false) = false ∧ art6_230t_lid2_voldoet .papier (some s) (some true) = true := by cases s <;> cases i <;> decide

/-- **Een pdf met onleesbaar kleine letters telt niet, bij de webwinkel noch aan de deur**; aan de telefoon valt er niets te lezen. -/
theorem art6_230v_leesbaar (l i : Bool) : art6_230v_lid1_voldoet (.andereDuurzame i) true true l = l ∧ art6_230v_lid1_voldoet .nietDuurzaam true true l = true ∧ art6_230v_lid1_voldoet .papier false true l = false ∧ art6_230v_lid1_voldoet .papier true false l = false ∧
    art6_230t_lid1_voldoet .papier true l = l ∧ art6_230t_lid1_voldoet .papier false l = false ∧ art6_230t_lid1_voldoet .nietDuurzaam true l = false ∧ art6_230t_lid1_voldoet (.andereDuurzame i) true l = (i && l) := by cases l <;> cases i <;> decide

/-- Art. 6:230v lid 7 onder a en b: is de bevestiging volledig? Zij bevat alle informatie van art. 6:230m lid 1 die in dit geval nodig was en niet al voor het sluiten op een duurzame gegevensdrager stond (`duurzaamVooraf`). `afstandBevestigd`: de bevestiging
van de toestemming en verklaring van art. 6:230p onder g; `none` als die er niet zijn. "Alle" informatie omvat altijd die over het ontbindingsrecht (h) of het ontbreken daarvan (k). -/
@[artikel "6:230v" 7]
def Informatieverstrekking.bevestigingVolledig (v : Informatieverstrekking) (s : Sluiting) (duurzaamVooraf inBevestiging : List Contractinformatie) (afstandBevestigd : Option Bool := none) : Bool :=
  afstandBevestigd.getD true && Contractinformatie.ontbindingGenoemd s (duurzaamVooraf ++ inBevestiging) && Contractinformatie.alle.all fun i => !v.nodig s i || duurzaamVooraf.contains i || inBevestiging.contains i

/-- **"Bedankt voor uw bestelling" is na een telefonische bestelling geen bevestiging**; kreeg de klant alles al per mail, dan wel. Koopt hij een download, dan staat ook zijn afstand van de bedenktijd erin.
Staat er nergens of hij kan ontbinden, dan is de bevestiging onvolledig. -/
theorem art6_230v_lid7_bedankt : let v : Informatieverstrekking := { gegeven := Contractinformatie.alle }; let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }; let zwijgt := Contractinformatie.alle.filter (·.altijd); let vast := .ontbindingsrecht :: zwijgt
    v.bevestigingVolledig web zwijgt [] = false ∧ v.bevestigingVolledig web [] zwijgt = false ∧ v.bevestigingVolledig web zwijgt [.geenOntbindingsrecht] = true ∧ v.bevestigingVolledig web [.ontbindingsrecht] zwijgt = true ∧
    v.bevestigingVolledig web [] [] = false ∧ v.bevestigingVolledig web vast [] = true ∧ v.bevestigingVolledig web [] vast = true ∧ v.bevestigingVolledig web [.kenmerken] (vast.erase .kenmerken) = true ∧ v.bevestigingVolledig web [] (vast.erase .prijs) = false ∧
    v.bevestigingVolledig web vast [] (some false) = false ∧ v.bevestigingVolledig web vast [] (some true) = true := by decide

/-- Art. 6:230v lid 7: de uiterste dag van de bevestiging: binnen een redelijke termijn na het sluiten, maar in elk geval bij de levering of voordat de dienst begint. -/
@[artikel "6:230v" 7]
def art6_230v_lid7_uiterlijk (redelijkeTermijnTot leveringOfAanvang : Dag) : Dag := min redelijkeTermijnTot leveringOfAanvang

/-- **Aan de deur krijgt de klant papier, tenzij hij e-mail goedvindt; na een telefoontje is een mail altijd genoeg, maar alleen praten nooit.** -/
theorem art6_230t_papier : (Drager.andereDuurzame false).voldoet true true = false ∧ (Drager.andereDuurzame true).voldoet true true = true ∧ (Drager.andereDuurzame false).voldoet false true = true ∧ Drager.nietDuurzaam.voldoet false true = false ∧ Drager.nietDuurzaam.voldoet false false = true ∧
    art6_230v_lid7_uiterlijk 30 5 = 5 := by decide

/-- Hoe de consument elektronisch bestelt (art. 6:230v lid 3). -/
@[artikel "6:230v" 3]
inductive Bestelwijze where
  /-- Met een knop of soortgelijke functie. `duidelijk`: de tekst erop maakt goed leesbaar en ondubbelzinnig duidelijk dat bestellen betalen betekent, zoals "bestelling met betalingsverplichting". -/
  | knop (duidelijk : Bool)
  /-- Anders, zoals met een antwoord per e-mail. `voorafDuidelijk`: voordat hij kon aanvaarden, was op niet mis te verstane wijze duidelijk gemaakt dat hij moet betalen. -/
  | anders (voorafDuidelijk : Bool)
  deriving DecidableEq, Repr

/-- Is hem duidelijk gemaakt dat de bestelling een betalingsverplichting inhoudt (art. 6:230v lid 3)? -/
@[artikel "6:230v" 3]
def Bestelwijze.betalingDuidelijk : Bestelwijze → Bool
  | .knop d | .anders d => d

/-- Een elektronisch bestelproces dat tot betalen verplicht (art. 6:230v lid 2 en 3). -/
@[artikel "6:230v" 2, artikel "6:230v" 3]
structure Bestelproces where
  /-- Lid 2: wat vlak voor de bestelling duidelijk en in het oog springend is getoond. -/
  getoond : List Contractinformatie
  wijze : Bestelwijze
  deriving DecidableEq, Repr

/-- Art. 6:230v lid 2: a, e, o, p en v, voor zover die nodig zijn. -/
@[artikel "6:230v" 2]
def Bestelproces.samenvattingVoldoet (b : Bestelproces) (v : Informatieverstrekking) (s : Sluiting) : Bool := Contractinformatie.alle.all fun i => !(["a", "e", "o", "p", "v"].contains i.letterM && v.nodig s i) || b.getoond.contains i

/-- Art. 6:230v lid 3, slot: is niet duidelijk gemaakt dat de bestelling tot betalen verplicht, dan is het contract vernietigbaar. Voor lid 2 noemt de wet dat gevolg niet. -/
@[artikel "6:230v" 3]
def Bestelproces.geldigheid (b : Bestelproces) : Geldigheid := if b.wijze.betalingDuidelijk then .geldig else .vernietigbaar

/-- **Een knop met "Bevestigen" is niet genoeg.** Wie zo een abonnement aanging, kan het laten vernietigen; ontbreekt alleen de samenvatting, dan niet op deze grond. Bestellen kan ook zonder knop, als vooraf duidelijk is dat het geld kost. -/
theorem art6_230v_knop (g : List Contractinformatie) : (Bestelproces.mk g (.knop false)).geldigheid = .vernietigbaar ∧ (Bestelproces.mk [] (.knop true)).geldigheid = .geldig ∧ (Bestelproces.mk g (.anders true)).geldigheid = .geldig ∧ (Bestelproces.mk g (.anders false)).geldigheid = .vernietigbaar ∧
    (Bestelproces.mk [] (.knop true)).samenvattingVoldoet { gegeven := [] } { afstandssysteem := true, opAfstandGesloten := true } = false := by refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- Andere eisen bij verkoop op afstand (art. 6:230v lid 4–6). -/
@[artikel "6:230v" 4, artikel "6:230v" 5, artikel "6:230v" 6]
inductive Afstandseis where
  /-- Lid 4: op een verkoopsite staat uiterlijk bij het begin van het bestellen, duidelijk en leesbaar, of er leveringsbeperkingen zijn en welke betaalmiddelen worden aanvaard. -/
  | beperkingenEnBetaalmiddelen (uiterlijkBijBegin duidelijkEnLeesbaar beperkingen betaalmiddelen : Bool)
  /-- Lid 5: een medium met weinig ruimte of tijd: dan via dat medium ten minste a, b, e, h (zonder modelformulier) en o, voor zover die in dit geval nodig zijn. De overige nodige informatie (`elders`) komt op een andere, passende wijze.
  Is er geen ontbindingsrecht (k), dan mag dat ook elders staan; het ontbindingsrecht zelf (h) niet. -/
  | beperktMedium (viaMedium : Informatieverstrekking) (elders : List Contractinformatie) (eldersPassend : Bool)
  /-- Lid 6: een verkoopgesprek per telefoon begint met wie belt, namens wie (`none`: voor zichzelf) en met welk commercieel doel. -/
  | telefoongesprek (identiteit : Bool) (opdrachtgever : Option Bool) (commercieelDoel : Bool)
  deriving DecidableEq, Repr

@[artikel "6:230v" 4, artikel "6:230v" 5, artikel "6:230v" 6]
def Afstandseis.voldaan : Afstandseis → Bool
  | .beperkingenEnBetaalmiddelen b d l m => b && d && l && m
  | .telefoongesprek i o d => i && o.getD true && d
  | .beperktMedium v elders passend => (elders.isEmpty || passend) && v.duidelijkEnVooraf &&
      Contractinformatie.ontbindingGenoemd { afstandssysteem := true, opAfstandGesloten := true } (v.gegeven ++ elders.filter (· != .ontbindingsrecht)) && [Contractinformatie.kenmerken, .identiteit, .prijs, .ontbindingsrecht, .duurEnOpzegging].all (fun i => !v.nodig { afstandssysteem := true, opAfstandGesloten := true } i || v.gegeven.contains i) &&
      Contractinformatie.alle.all fun i => !v.nodig { afstandssysteem := true, opAfstandGesloten := true } i || v.gegeven.contains i || elders.contains i

/-- Art. 6:230v lid 6: moet het contract na een telefoongesprek schriftelijk worden aangegaan? Bij geregelde diensten of levering van gas, elektriciteit, water of stadsverwarming, maar niet bij verlenging of vernieuwing. -/
@[artikel "6:230v" 6]
def art6_230v_lid6_schriftelijk (gevolgVanVerkoopgesprek geregeldeDienstOfLevering verlengingOfVernieuwing : Bool) : Bool := gevolgVanVerkoopgesprek && geregeldeDienstOfLevering && !verlengingOfVernieuwing

/-- **Een energiecontract sluit je niet met "ja" aan de telefoon.** Zonder handtekening of een elektronische vorm die daaraan gelijkstaat (art. 6:227a), ontbreekt de vorm die de wet eist. Verlengen kan wel mondeling. -/
theorem art6_230v_energie (e : ElektronischeVorm) : art6_230v_lid6_schriftelijk true true false = true ∧ art6_230v_lid6_schriftelijk true true true = false ∧ Verklaringsvorm.mondeling.voldoet (art6_230v_lid6_schriftelijk true true false) = false ∧
    Verklaringsvorm.mondeling.voldoet (art6_230v_lid6_schriftelijk true true true) = true ∧ ({ e with momentVast := false } : ElektronischeVorm).alsSchriftelijk = false := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [ElektronischeVorm.alsSchriftelijk]⟩

/-- **In een sms of televisiespotje mag veel weg, maar niet de prijs.** De duur hoort erin bij een abonnement, niet bij een eenmalige koop, en het adres mag in een mail erna, maar niet wegblijven. -/
theorem art6_230v_sms : let mail := [Contractinformatie.adresEnContact, .uitvoering]; let sms (van gegeven : List Contractinformatie) := (Afstandseis.beperktMedium { vanToepassing := van, gegeven := gegeven } mail true).voldaan; let abonnement := [Contractinformatie.ontbindingsrecht, .duurEnOpzegging]
    sms abonnement [.kenmerken, .identiteit, .prijs, .ontbindingsrecht, .duurEnOpzegging] = true ∧ sms abonnement [.kenmerken, .identiteit, .ontbindingsrecht, .duurEnOpzegging] = false ∧ sms abonnement [.kenmerken, .identiteit, .prijs, .ontbindingsrecht] = false ∧
    sms [.ontbindingsrecht] [.kenmerken, .identiteit, .prijs, .ontbindingsrecht] = true ∧ sms [.ontbindingsrecht] [.kenmerken, .identiteit, .prijs] = false ∧
    let compleet : Informatieverstrekking := { gegeven := [.kenmerken, .identiteit, .prijs, .ontbindingsrecht] }
    (Afstandseis.beperktMedium compleet mail true).voldaan = true ∧ (Afstandseis.beperktMedium compleet mail false).voldaan = false ∧ (Afstandseis.beperktMedium compleet [.uitvoering] true).voldaan = false ∧ (Afstandseis.beperktMedium { compleet with duidelijkEnVooraf := false } mail true).voldaan = false := by decide

/-- **Een sms met een mail erna die geen van beide iets over ontbinden zeggen, is niet genoeg** (art. 6:230v lid 5 en 6:230m lid 1 onder h en k). Dat er geen bedenktijd is, mag in de mail staan; dat er wel een is, moet in de sms. -/
theorem art6_230v_lid5_ontbindingGenoemd : let sms (erbij inMail : List Contractinformatie) := (Afstandseis.beperktMedium { gegeven := [.kenmerken, .identiteit, .prijs] ++ erbij } ([.adresEnContact, .uitvoering] ++ inMail) true).voldaan
    sms [] [] = false ∧ sms [] [.geenOntbindingsrecht] = true ∧ sms [.geenOntbindingsrecht] [] = true ∧ sms [.ontbindingsrecht] [] = true ∧ sms [] [.ontbindingsrecht] = false := by decide

/-- **De prijs en de bedenktijd mogen niet alleen in de mail erna staan**: die horen in de sms zelf (art. 6:230v lid 5). Wat nergens staat, zoals de levering, ontbreekt. Een sms die zegt dat er geen bedenktijd is, wordt niet goed door een mail die zegt van wel. -/
theorem art6_230v_lid5_alleenInMail : let sms (gegeven elders : List Contractinformatie) := (Afstandseis.beperktMedium { vanToepassing := [.ontbindingsrecht], gegeven := gegeven } elders true).voldaan
    sms [.kenmerken, .identiteit, .ontbindingsrecht] [.prijs, .adresEnContact, .uitvoering] = false ∧ sms [.kenmerken, .identiteit, .prijs] [.ontbindingsrecht, .adresEnContact, .uitvoering] = false ∧
    sms [.kenmerken, .identiteit, .prijs, .geenOntbindingsrecht] [.ontbindingsrecht, .adresEnContact, .uitvoering] = false ∧
    sms [.kenmerken, .identiteit, .prijs, .ontbindingsrecht] [.adresEnContact] = false ∧ sms [.kenmerken, .identiteit, .prijs, .ontbindingsrecht] [.adresEnContact, .uitvoering] = true := by decide

/-- **Een callcenter noemt aan het begin zichzelf, zijn opdrachtgever en dat het iets wil verkopen**, en een webwinkel zegt voor het bestellen waar hij niet levert en hoe je betaalt. Elk van die eisen telt op zichzelf. -/
theorem art6_230v_beginGesprek (a b c d : Bool) : ((Afstandseis.telefoongesprek a (some b) c).voldaan = true ↔ a = true ∧ b = true ∧ c = true) ∧ (Afstandseis.telefoongesprek true none true).voldaan = true ∧ (Afstandseis.telefoongesprek a none false).voldaan = false ∧
    ((Afstandseis.beperkingenEnBetaalmiddelen a b c d).voldaan = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true) := by cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Art. 6:230u: verboden is een aanbod buiten de verkoopruimte als de handelaar weet of redelijkerwijs moet vermoeden dat de consument het niet kan dragen. `c` is het contract dat hij aanbiedt. De afdeling moet daarop van
toepassing zijn (art. 6:230h). Leeskeuze: dus niet bij een verbintenis van ten hoogste € 50, al zou art. 6:230h lid 2 onder a naar de letter alleen gesloten overeenkomsten kunnen bedoelen en niet het aanbod. -/
@[artikel "6:230u", artikel "6:230h" 2]
def art6_230u_verboden (c : Consumentencontract) (weetOfMoetVermoeden bovenDraagkracht : Bool) : Bool := c.regelGeldt ("u", 1) && c.sluiting.buitenVerkoopruimte && weetOfMoetVermoeden && bovenDraagkracht

/-- **Aan de deur mag je een bijstandsgerechtigde geen dure stofzuiger opdringen; in de winkel en op internet geldt dit verbod niet.** Aan de deur ook niet voor iets van ten hoogste € 50, en niet als de handelaar niets hoefde te vermoeden of de klant het kan betalen. Wat er met het contract gebeurt, zegt art. 6:230u niet: dat volgt uit art. 3:40 lid 2 en is bij een beschermende bepaling
vernietigbaarheid. -/
theorem art6_230u_stofzuiger : let c (s : Sluiting) (p : Nat) : Consumentencontract := { sluiting := s, prestatie := .prijs p }; let deur : Sluiting := { samenAanwezig := true }
    art6_230u_verboden (c deur 80000) true true = true ∧ art6_230u_verboden (c { afstandssysteem := true, opAfstandGesloten := true } 80000) true true = false ∧ art6_230u_verboden (c { samenAanwezig := true, inVerkoopruimte := true } 80000) true true = false ∧
    art6_230u_verboden (c deur 5000) true true = false ∧ art6_230u_verboden (c deur 5001) true true = true ∧ art6_230u_verboden (c deur 80000) false true = false ∧ art6_230u_verboden (c deur 80000) true false = false ∧
    Wetsstrijd.gevolg { beschermtEenPartij := true } .meerzijdig = .vernietigbaar := by decide

/-! ## Grenzen -/

/-- **Precies € 50 aan de deur valt nog buiten de regels, een cent meer niet.** -/
theorem art6_230h_precies : let c (p : Nat) : Consumentencontract := { sluiting := { samenAanwezig := true }, prestatie := .prijs p }
    (c 5000).regelGeldt ("o", 1) = false ∧ (c 5001).regelGeldt ("o", 1) = true := by decide

/-- **Wat er bij een pakketreis en een vervoerbewijs overblijft**, lid voor lid. -/
theorem art6_230h_overgebleven : ((List.range 9).filter fun l => BijzonderContract.pakketreis.regelGeldt ("v", l)) = [2, 3, 6] ∧ ((List.range 9).filter fun l => BijzonderContract.personenvervoer.regelGeldt ("v", l)) = [2, 3] ∧
    ((List.range 5).filter fun l => BijzonderContract.personenvervoer.regelGeldt ("i", l)) = [1] ∧ BijzonderContract.pakketreis.regelGeldt ("i", 1) = false := by decide

/-- **In de winkel is ieder van de vier vaste gegevens op zichzelf verplicht**, en een ander gegeven zodra het van toepassing is. -/
theorem art6_230l_elkGegeven : let winkel : Sluiting := { samenAanwezig := true, inVerkoopruimte := true }
    (Contractinformatie.alle.filter fun i => ({ gegeven := [] } : Informatieverstrekking).nodig winkel i) = [.kenmerken, .identiteit, .adresEnContact, .prijs] ∧ ({ gegeven := [], vanToepassing := [.duurEnOpzegging] } : Informatieverstrekking).nodig winkel .duurEnOpzegging = true ∧
    ({ gegeven := [], vanToepassing := [.ontbindingsrecht] } : Informatieverstrekking).nodig winkel .ontbindingsrecht = false := by decide

/-- **De samenvatting bij de bestelknop hoeft niet alles te herhalen**: kenmerken en prijs altijd, de duur alleen als die er is. Het adres hoort er niet bij. -/
theorem art6_230v_samenvatting : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    (Bestelproces.mk [.kenmerken, .prijs] (.knop true)).samenvattingVoldoet { gegeven := [] } web = true ∧ (Bestelproces.mk [.kenmerken] (.knop true)).samenvattingVoldoet { gegeven := [] } web = false ∧
    (Bestelproces.mk [.kenmerken, .prijs] (.knop true)).samenvattingVoldoet { gegeven := [], vanToepassing := [.duurEnOpzegging] } web = false := by decide

end Wetgeving.BurgerlijkWetboek
