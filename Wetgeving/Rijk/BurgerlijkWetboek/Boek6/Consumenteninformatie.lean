import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 6: overeenkomsten tussen handelaren en consumenten (art. 6:230g–6:230n, 6:230t lid 1 en 2, 6:230u en 6:230v lid 1–7)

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

/-- **Een keuken met montage is een koop, en de bemiddelingssite kan zich niet achter de verkoper verschuilen.** De bedenktijd begint dan pas bij de levering. -/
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

/-- Art. 6:230h lid 2, 4 en 5: geldt deze bepaling toch voor het bijzondere contract? Bij een pakketreis blijven 6:230j, 6:230k en 6:230v lid 2, 3 en 6 over, bij personenvervoer 6:230i lid 1, 6:230j, 6:230k en 6:230v lid 2 en 3, en bij financiële
diensten alleen paragraaf 6. -/
@[artikel "6:230h" 2, artikel "6:230h" 4, artikel "6:230h" 5]
def BijzonderContract.regelGeldt (b : BijzonderContract) (r : Consumentenregel) : Bool := match b with
  | .financieel => ["w", "x", "y", "z"].contains r.1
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

/-- Art. 6:230h lid 2 onder a en lid 3: een klein contract buiten de verkoopruimte: samen met wat er tegelijk bij is gekocht ten hoogste € 50. -/
@[artikel "6:230h" 2, artikel "6:230h" 3]
def Consumentencontract.kleinAanDeDeur (c : Consumentencontract) : Bool := c.sluiting.buitenVerkoopruimte && match c.prestatie with
  | .prijs p => decide (p + c.aanverwant ≤ 5000)
  | _ => false

/-- Art. 6:230h: geldt deze regel van de afdeling voor dit contract? -/
@[artikel "6:230h" 1, artikel "6:230h" 2, artikel "6:230h" 4, artikel "6:230h" 5]
def Consumentencontract.regelGeldt (c : Consumentencontract) (r : Consumentenregel) : Bool :=
  c.consument.consument && c.handelaar.inBeroepOfBedrijf && c.prestatie.telt && !c.kleinAanDeDeur && c.bijzonder.all (·.regelGeldt r)

/-- **Een gratis app die je gegevens verkoopt, valt onder de consumentenregels; een gratis app die alleen je mailadres nodig heeft om te werken niet.** -/
theorem art6_230h_gratisApp (r : Consumentenregel) : ({ soort := .digitaleInhoud, prestatie := .persoonsgegevens true false } : Consumentencontract).regelGeldt r = true ∧ ({ soort := .digitaleInhoud, prestatie := .persoonsgegevens true true } : Consumentencontract).regelGeldt r = false := by
  constructor <;> rfl

/-- **Aan de deur geldt de grens van € 50 voor alles samen.** Twee dingen van € 30 tegelijk vallen dus onder de regels. In een webwinkel bestaat die grens niet. -/
theorem art6_230h_vijftig : let deur : Sluiting := { samenAanwezig := true }
    ({ sluiting := deur, prestatie := .prijs 3000 } : Consumentencontract).regelGeldt ("o", 1) = false ∧ ({ sluiting := deur, prestatie := .prijs 3000, aanverwant := 3000 } : Consumentencontract).regelGeldt ("o", 1) = true ∧
    ({ sluiting := { afstandssysteem := true, opAfstandGesloten := true }, prestatie := .prijs 500 } : Consumentencontract).regelGeldt ("o", 1) = true := by decide

/-- **Een treinkaartje kun je niet binnen veertien dagen terugsturen, maar de bestelknop moet wel duidelijk zijn** en een toeslag voor je bankpas is begrensd. Bij een pakketreis is dat net zo. -/
theorem art6_230h_trein (b : BijzonderContract) (h : b = .personenvervoer ∨ b = .pakketreis) : b.regelGeldt ("o", 1) = false ∧ b.regelGeldt ("v", 3) = true ∧ b.regelGeldt ("k", 1) = true ∧ b.regelGeldt ("m", 1) = false := by
  rcases h with h | h <;> subst h <;> decide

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

/-- Art. 6:230k: wat de handelaar hoogstens mag vragen voor een betaalmiddel (lid 1: zijn eigen kosten) en voor bellen over het contract (lid 2: het basistarief). -/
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
alleen bij zulke contracten, al zegt de tekst dat niet. -/
@[artikel "6:230m" 1]
def Contractinformatie.altijd (i : Contractinformatie) : Bool := [Contractinformatie.kenmerken, .identiteit, .adresEnContact, .prijs, .uitvoering].contains i

/-- Wat er vooraf is verteld. -/
@[artikel "6:230l", artikel "6:230m" 1, artikel "6:230n" 4]
structure Informatieverstrekking where
  /-- De onderdelen die in dit geval van toepassing zijn, naast de vaste. -/
  vanToepassing : List Contractinformatie := []
  gegeven : List Contractinformatie
  /-- Duidelijk en begrijpelijk, en voordat de consument gebonden is, ook aan zijn aanbod. -/
  duidelijkEnVooraf : Bool := true
  /-- Art. 6:230l: dit bleek al duidelijk uit de context. Voor op afstand en buiten de verkoopruimte telt dat niet. -/
  uitContext : List Contractinformatie := []
  deriving DecidableEq, Repr

/-- Moest dit onderdeel worden gegeven? -/
@[artikel "6:230l", artikel "6:230m" 1]
def Informatieverstrekking.nodig (v : Informatieverstrekking) (s : Sluiting) (i : Contractinformatie) : Bool :=
  if s.opAfstand || s.buitenVerkoopruimte then i.altijd || v.vanToepassing.contains i
  else i.letterL.isSome && (i == .kenmerken || i == .identiteit || i == .adresEnContact || i == .prijs || v.vanToepassing.contains i) && !v.uitContext.contains i

/-- Art. 6:230l en 6:230m lid 1: is er genoeg verteld? De handelaar moet dat bewijzen (art. 6:230n lid 4). -/
@[artikel "6:230l", artikel "6:230m" 1, artikel "6:230n" 4]
def Informatieverstrekking.voldoet (v : Informatieverstrekking) (s : Sluiting) (handelaarBewijst : Bool := true) : Bool := v.duidelijkEnVooraf && handelaarBewijst && Contractinformatie.alle.all fun i => !v.nodig s i || v.gegeven.contains i

/-- **De lijst voor de webwinkel is compleet: 26 onderdelen, van a tot en met z; die voor de winkel gaat van a tot en met n.** -/
theorem art6_230m_compleet : Contractinformatie.alle.map (·.letterM) = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l", "m", "n", "o", "p", "q", "r", "s", "t", "u", "v", "w", "x", "y", "z"] ∧
    (Contractinformatie.alle.filterMap (·.letterL)).eraseDups.length = 14 ∧ ∀ i : Contractinformatie, Contractinformatie.alle.contains i = true := by refine ⟨by decide, by decide +kernel, fun i => by cases i <;> decide⟩

/-- **In de winkel mag de klant zelf om zich heen kijken, op internet niet.** Wat in de winkel uit de context blijkt, moet in de webwinkel toch worden verteld. -/
theorem art6_230l_context : let v : Informatieverstrekking := { gegeven := [], uitContext := [.kenmerken, .identiteit, .adresEnContact, .prijs] }
    v.voldoet { samenAanwezig := true, inVerkoopruimte := true } = true ∧ v.voldoet { afstandssysteem := true, opAfstandGesloten := true } = false ∧ v.voldoet { samenAanwezig := true, inVerkoopruimte := true } false = false := by decide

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

/-- Art. 6:230n lid 3: bijkomende kosten (onder e en i) die niet zijn opgegeven, hoeft de consument niet te betalen. -/
@[artikel "6:230n" 3]
def Informatieverstrekking.bijkomendeKosten (v : Informatieverstrekking) (onder : Contractinformatie) (kosten : Nat) : Nat := if (onder == .prijs || onder == .terugzendkosten) && !v.gegeven.contains onder then 0 else kosten

/-- **Verzendkosten die pas bij de deur blijken, betaal je niet**, en een levertijd van drie dagen wordt niet stilletjes drie weken. -/
theorem art6_230n_verzendkosten (k : Nat) (d d' : String) : ({ gegeven := [.kenmerken] } : Informatieverstrekking).bijkomendeKosten .prijs k = 0 ∧ ({ gegeven := [.prijs] } : Informatieverstrekking).bijkomendeKosten .prijs k = k ∧ art6_230n_lid2_geldt d d' false = d ∧
    art6_230n_lid1_model.map (·.letterM) = ["h", "i", "j"] := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- **Wie zijn adres of prijs weglaat, schendt twee regels**: deze plicht (art. 6:230m) en, bij reclame, het verbod op misleidende omissies (art. 6:193f onder b). Het gevolg verschilt: daar is het contract vernietigbaar, hier zijn de kosten niet
verschuldigd. -/
theorem art6_230m_metOmissie (p : Partij) (h : p.inBeroepOfBedrijf = true) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    ({ gegeven := [.kenmerken, .identiteit, .uitvoering] } : Informatieverstrekking).voldoet web = false ∧
    ({ van := p, grond := .omissie .weggelaten (BijzondereInformatie.overeenkomstOpAfstand true).essentieel true } : Handelspraktijk).onrechtmatig = true := by
  refine ⟨by decide, ?_⟩
  simp [Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Partij.handelaar, h, Oneerlijkheidsgrond.oneerlijk, Oneerlijkheidsgrond.misleidend, Informatielot.misleidendeOmissie, BijzondereInformatie.essentieel]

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

/-- Art. 6:230v lid 7: de uiterste dag van de bevestiging: binnen een redelijke termijn na het sluiten, maar in elk geval bij de levering of voordat de dienst begint. -/
@[artikel "6:230v" 7]
def art6_230v_lid7_uiterlijk (redelijkeTermijnTot leveringOfAanvang : Dag) : Dag := min redelijkeTermijnTot leveringOfAanvang

/-- **Aan de deur krijgt de klant papier, tenzij hij e-mail goedvindt; na een telefoontje is een mail altijd genoeg, maar alleen praten nooit.** -/
theorem art6_230t_papier : (Drager.andereDuurzame false).voldoet true true = false ∧ (Drager.andereDuurzame true).voldoet true true = true ∧ (Drager.andereDuurzame false).voldoet false true = true ∧ Drager.nietDuurzaam.voldoet false true = false ∧ Drager.nietDuurzaam.voldoet false false = true ∧
    art6_230v_lid7_uiterlijk 30 5 = 5 := by decide

/-- Een elektronisch bestelproces dat tot betalen verplicht (art. 6:230v lid 2 en 3). -/
@[artikel "6:230v" 2, artikel "6:230v" 3]
structure Bestelproces where
  /-- Lid 2: wat vlak voor de bestelling duidelijk en in het oog springend is getoond. -/
  getoond : List Contractinformatie
  /-- Lid 3: de tekst op de knop maakt goed leesbaar en ondubbelzinnig duidelijk dat bestellen betalen betekent, zoals "bestelling met betalingsverplichting". -/
  knopDuidelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 6:230v lid 2: a, e, o, p en v, voor zover die nodig zijn. -/
@[artikel "6:230v" 2]
def Bestelproces.samenvattingVoldoet (b : Bestelproces) (v : Informatieverstrekking) (s : Sluiting) : Bool := Contractinformatie.alle.all fun i => !(["a", "e", "o", "p", "v"].contains i.letterM && v.nodig s i) || b.getoond.contains i

/-- Art. 6:230v lid 3, slot: zonder duidelijke knop is het contract vernietigbaar. Voor lid 2 noemt de wet dat gevolg niet. -/
@[artikel "6:230v" 3]
def Bestelproces.geldigheid (b : Bestelproces) : Geldigheid := if b.knopDuidelijk then .geldig else .vernietigbaar

/-- **Een knop met "Bevestigen" is niet genoeg.** Wie zo een abonnement aanging, kan het laten vernietigen; ontbreekt alleen de samenvatting, dan niet op deze grond. -/
theorem art6_230v_knop (g : List Contractinformatie) : (Bestelproces.mk g false).geldigheid = .vernietigbaar ∧ (Bestelproces.mk [] true).geldigheid = .geldig ∧
    (Bestelproces.mk [] true).samenvattingVoldoet { gegeven := [] } { afstandssysteem := true, opAfstandGesloten := true } = false := by refine ⟨rfl, rfl, by decide⟩

/-- Andere eisen bij verkoop op afstand (art. 6:230v lid 4–6). -/
@[artikel "6:230v" 4, artikel "6:230v" 5, artikel "6:230v" 6]
inductive Afstandseis where
  /-- Lid 4: op een verkoopsite staan uiterlijk bij het begin van het bestellen de leveringsbeperkingen en betaalmiddelen. -/
  | beperkingenEnBetaalmiddelen (uiterlijkBijBegin : Bool)
  /-- Lid 5: een medium met weinig ruimte of tijd: dan ten minste a, b, e, h (zonder modelformulier) en o; de rest op een andere passende wijze. -/
  | beperktMedium (gegeven : List Contractinformatie) (restPassend : Bool)
  /-- Lid 6: een verkoopgesprek per telefoon begint met wie belt, voor wie en met welk commercieel doel. -/
  | telefoongesprek (identiteitEnDoelAanHetBegin : Bool)
  deriving DecidableEq, Repr

@[artikel "6:230v" 4, artikel "6:230v" 5, artikel "6:230v" 6]
def Afstandseis.voldaan : Afstandseis → Bool
  | .beperkingenEnBetaalmiddelen b | .telefoongesprek b => b
  | .beperktMedium g r => r && [Contractinformatie.kenmerken, .identiteit, .prijs, .ontbindingsrecht, .duurEnOpzegging].all g.contains

/-- Art. 6:230v lid 6: moet het contract na een telefoongesprek schriftelijk worden aangegaan? Bij geregelde diensten of levering van gas, elektriciteit, water of stadsverwarming, maar niet bij verlenging of vernieuwing. -/
@[artikel "6:230v" 6]
def art6_230v_lid6_schriftelijk (gevolgVanVerkoopgesprek geregeldeDienstOfLevering verlengingOfVernieuwing : Bool) : Bool := gevolgVanVerkoopgesprek && geregeldeDienstOfLevering && !verlengingOfVernieuwing

/-- **Een energiecontract sluit je niet met "ja" aan de telefoon.** Zonder handtekening of een elektronische vorm die daaraan gelijkstaat (art. 6:227a), ontbreekt de vorm die de wet eist. Verlengen kan wel mondeling. -/
theorem art6_230v_energie (e : ElektronischeVorm) : art6_230v_lid6_schriftelijk true true false = true ∧ art6_230v_lid6_schriftelijk true true true = false ∧ Verklaringsvorm.mondeling.voldoet (art6_230v_lid6_schriftelijk true true false) = false ∧
    Verklaringsvorm.mondeling.voldoet (art6_230v_lid6_schriftelijk true true true) = true ∧ ({ e with momentVast := false } : ElektronischeVorm).alsSchriftelijk = false := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [ElektronischeVorm.alsSchriftelijk]⟩

/-- **In een sms of televisiespotje mag veel weg, maar niet de prijs.** -/
theorem art6_230v_sms : (Afstandseis.beperktMedium [.kenmerken, .identiteit, .prijs, .ontbindingsrecht, .duurEnOpzegging] true).voldaan = true ∧ (Afstandseis.beperktMedium [.kenmerken, .identiteit, .ontbindingsrecht, .duurEnOpzegging] true).voldaan = false ∧
    (Afstandseis.telefoongesprek false).voldaan = false := by decide

/-- Art. 6:230u: verboden is een aanbod buiten de verkoopruimte als de handelaar weet of redelijkerwijs moet vermoeden dat de consument het niet kan dragen. -/
@[artikel "6:230u"]
def art6_230u_verboden (s : Sluiting) (weetOfMoetVermoeden bovenDraagkracht : Bool) : Bool := s.buitenVerkoopruimte && weetOfMoetVermoeden && bovenDraagkracht

/-- **Aan de deur mag je een bijstandsgerechtigde geen dure stofzuiger opdringen; in de winkel en op internet geldt dit verbod niet.** Wat er met het contract gebeurt, zegt art. 6:230u niet: dat volgt uit art. 3:40 lid 2 en is bij een beschermende bepaling
vernietigbaarheid. -/
theorem art6_230u_stofzuiger : art6_230u_verboden { samenAanwezig := true } true true = true ∧ art6_230u_verboden { afstandssysteem := true, opAfstandGesloten := true } true true = false ∧ art6_230u_verboden { samenAanwezig := true, inVerkoopruimte := true } true true = false ∧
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
    (Bestelproces.mk [.kenmerken, .prijs] true).samenvattingVoldoet { gegeven := [] } web = true ∧ (Bestelproces.mk [.kenmerken] true).samenvattingVoldoet { gegeven := [] } web = false ∧
    (Bestelproces.mk [.kenmerken, .prijs] true).samenvattingVoldoet { gegeven := [], vanToepassing := [.duurEnOpzegging] } web = false := by decide

end Wetgeving.BurgerlijkWetboek
