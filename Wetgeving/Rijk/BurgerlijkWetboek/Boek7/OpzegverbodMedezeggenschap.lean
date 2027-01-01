import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bijstand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Faciliteiten
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05.Schakels

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: niet opzeggen bij medezeggenschap (art. 7:670 lid 4, 10, 12 en 13)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De andere opzegverboden staan in `OpzegverbodZiekte.lean` en `Opzegverboden.lean`, de uitzonderingen van art. 7:670a in het laatste bestand.

**Lezingen.**
1. *Korter dan twee jaar geleden (lid 10 onder a).* Geteld vanaf de dag na de laatste dag van het lidmaatschap, tot en met dezelfde datum twee jaar later. Andere lezing: op die laatste datum is het al twee jaar geleden.
2. *Vaste commissie van die raden of van een onderdeelcommissie (lid 4 onder 1°).* Lid van een vaste commissie van een van de drie raden, of van een onderdeelcommissie van de ondernemingsraad. Andere lezing: alleen van een vaste commissie van de onderdeelcommissie.
3. *Een commissie van die raden (lid 10 onder a).* Elke commissie, ook een voorbereidingscommissie: het woord "vaste" ontbreekt hier.
4. *Een Europese ondernemingsraad van elders.* Lid 12 en 13 gaan over de SE- en de SCE-ondernemingsraad. Ook een Europese ondernemingsraad die in een andere staat ter uitvoering van de richtlijn is ingesteld, is er een "als bedoeld in de Wet op de Europese ondernemingsraden": art. 4 van die wet beschermt elke werknemer in Nederland die lid is van "een Europese ondernemingsraad", zonder
   de woorden "ingesteld krachtens deze wet" van art. 5, en art. 23 noemt zo'n raad uit een andere staat. Andere lezing: lid 12 en 13 breiden alleen de andere twee uit, zodat een raad naar buitenlands recht hier niet meetelt.
5. *Nog geen lid (WOR 21).* Wie op de dag van opzegging nog moet aantreden, heeft nog geen rol als lid. Stond hij op een kandidatenlijst, dan is dat een eigen band.
6. *De gewezen secretaris (WOR 21).* De eerste volzin van dat artikel, die ook gewezen leden beschermt, is op de secretaris "van overeenkomstige toepassing"; ook een gewezen secretaris mag dus geen nadeel hebben. Andere lezing: hij is alleen beschermd zolang hij secretaris is, want over een gewezen secretaris zwijgt de tekst. Art. 7:670 lid 10 noemt hem in elk geval niet.
7. *Een commissie van de personeelsvertegenwoordiging.* Art. 7:670 lid 4 en 10 noemen alleen commissies "van die raden", dus wie alleen in zo'n commissie zit, heeft geen opzegverbod. Art. 21 Wet op de ondernemingsraden is via art. 35c lid 3 van overeenkomstige toepassing en beschermt ook commissieleden. Andere lezing: "vaste commissie … van een personeelsvertegenwoordiging" in lid 4 onder 1° omvat hen wel.

**Invoer.** Of iemand lid, kandidaat of secretaris is. De Wet rol werknemers bij Europese rechtspersonen staat niet in Lean, en van de Wet op de Europese ondernemingsraden nog geen regels.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Commissiesoort Medezeggenschapsrol Orgaan art21_verboden)
open Arbeidsomstandighedenwet (Bijstandverlener Arbodeskundige)

/-- Een tijd waarin iets het geval is. -/
@[artikel "7:670" 2, artikel "7:670" 3, artikel "7:670" 4, artikel "7:670" 10]
structure Beschermingstijd where
  van : Dag
  /-- De laatste dag; `none`: nog niet bekend. -/
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Valt dag `op` erin? -/
@[artikel "7:670" 2, artikel "7:670" 3, artikel "7:670" 4, artikel "7:670" 10]
def Beschermingstijd.omvat (t : Beschermingstijd) (op : Dag) : Bool := decide (t.van ≤ op) && t.totEnMet.all (op ≤ ·)

/-! ## De organen (art. 7:670 lid 4, 12 en 13) -/

/-- De drie raden van art. 7:670 lid 4 onder 1°. -/
@[artikel "7:670" 4]
inductive Medezeggenschapsraad where
  | ondernemingsraad
  | centraleOndernemingsraad
  | groepsondernemingsraad
  deriving DecidableEq, Repr

/-- Op welke regeling Europese medezeggenschap berust. -/
@[artikel "7:670" 4]
inductive EuropeseMedezeggenschap where
  /-- 2°: de Wet op de Europese ondernemingsraden. -/
  | eor
  /-- 3°: hoofdstuk 1 van de Wet rol werknemers bij Europese rechtspersonen. -/
  | se
  /-- 4°: hoofdstuk 2 van die wet. -/
  | sce
  deriving DecidableEq, Repr

/-- Naar welk recht een Europese raad is ingesteld. -/
@[artikel "7:670" 4, artikel "7:670" 12, artikel "7:670" 13]
inductive Raadsrecht where
  | nederlands
  /-- Lid 12 en 13: het orgaan vertegenwoordigt de werknemers in een SE of SCE met "haar statutaire zetel … in een andere lidstaat"; of een Europese ondernemingsraad uit een andere staat (lezing 4). `terOmzetting`: het is ingesteld krachtens nationaal recht van die staat ter omzetting van de richtlijn. -/
  | andereLidstaat (terOmzetting : Bool)
  deriving DecidableEq, Repr

/-- Wat iemand in de Europese medezeggenschap doet. -/
@[artikel "7:670" 4, artikel "7:670" 10]
inductive Europeserol where
  /-- Lid van een bijzondere onderhandelingsgroep. -/
  | onderhandelaar
  /-- Lid van de Europese ondernemingsraad, de SE- of de SCE-ondernemingsraad. -/
  | raadslid (recht : Raadsrecht)
  /-- "als werknemersvertegenwoordiger lid … van het toezichthoudend of het bestuursorgaan". -/
  | inVennootschapsorgaan
  /-- Vertegenwoordiger "bij een andere wijze van informatieverstrekking en raadpleging van werknemers". -/
  | andereWijze
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 4 onder 2° tot en met 4°, lid 12 en lid 13: noemt lid 4 deze rol bij deze regeling? -/
@[artikel "7:670" 4, artikel "7:670" 12, artikel "7:670" 13]
def Europeserol.genoemd (g : EuropeseMedezeggenschap) : Europeserol → Bool
  | .onderhandelaar | .andereWijze | .raadslid .nederlands => true
  | .raadslid (.andereLidstaat terOmzetting) => terOmzetting
  | .inVennootschapsorgaan => g != .eor

/-- Waarvan een werknemer lid is, of waarvoor hij kandidaat of secretaris is. -/
@[artikel "7:670" 4, artikel "7:670" 10]
inductive Medezeggenschapsplaats where
  | raad (r : Medezeggenschapsraad)
  /-- Een commissie van een raad; de soorten zijn die van art. 15 Wet op de ondernemingsraden. -/
  | commissie (van : Medezeggenschapsraad) (soort : Commissiesoort)
  | personeelsvertegenwoordiging
  /-- Een commissie die de personeelsvertegenwoordiging "met toestemming van de ondernemer" instelde (art. 35c lid 5 en 35d lid 3 Wet op de ondernemingsraden). -/
  | commissieVanPersoneelsvertegenwoordiging
  | europees (regeling : EuropeseMedezeggenschap) (rol : Europeserol)
  deriving DecidableEq, Repr

vereist WetOpDeEuropeseOndernemingsraden art "4" lid 1 voor Medezeggenschapsplaats omdat "art. 7:670 lid 4 onder 2° en lid 10 onder a: de leden van de onderhandelingsgroep en de Europese ondernemingsraad"

/-- Art. 7:670 lid 4, eerste zin: is wie hier lid van is, beschermd? -/
@[artikel "7:670" 4]
def Medezeggenschapsplaats.onderLid4 : Medezeggenschapsplaats → Bool
  | .raad _ | .personeelsvertegenwoordiging => true
  | .commissie van soort => soort == .vast || (soort == .onderdeel && van == .ondernemingsraad)
  | .commissieVanPersoneelsvertegenwoordiging => false
  | .europees g rol => rol.genoemd g

/-- Art. 7:670 lid 10 onder a: blijft wie hier lid van was, nog twee jaar beschermd? Wie in het toezichthoudend of bestuursorgaan zat, staat er niet bij. -/
@[artikel "7:670" 10]
def Medezeggenschapsplaats.gewezenOnderLid10 : Medezeggenschapsplaats → Bool
  | .raad _ | .commissie .. | .personeelsvertegenwoordiging => true
  | .commissieVanPersoneelsvertegenwoordiging => false
  | .europees g rol => rol.genoemd g && rol != .inVennootschapsorgaan

/-- Art. 7:670 lid 10 onder b: is het "een voorbereidingscommissie" van een van de drie raden? -/
@[artikel "7:670" 10]
def Medezeggenschapsplaats.voorbereidend : Medezeggenschapsplaats → Bool
  | .commissie _ soort => soort == .voorbereiding
  | _ => false

/-- Art. 7:670 lid 10 onder a: kan iemand "op een kandidatenlijst" hiervoor staan? -/
@[artikel "7:670" 10]
def Medezeggenschapsplaats.metKandidatenlijst (p : Medezeggenschapsplaats) : Bool := p == .raad .ondernemingsraad || p == .personeelsvertegenwoordiging

/-! ## De secretaris (art. 7:670 lid 4, slot) -/

/-- Art. 7:670 lid 4, tweede zin: "aan de ondernemingsraad of de personeelsvertegenwoordiging een secretaris heeft toegevoegd". -/
@[artikel "7:670" 4]
def art7_670_lid4_secretarisTweedeZin (bij : Medezeggenschapsplaats) (doorWerkgever : Bool) : Bool := doorWerkgever && (bij == .raad .ondernemingsraad || bij == .personeelsvertegenwoordiging)

/-- Art. 7:670 lid 4, derde zin: "aan de ondernemingsraad een secretaris heeft toegevoegd". -/
@[artikel "7:670" 4]
def art7_670_lid4_secretarisDerdeZin (bij : Medezeggenschapsplaats) (doorWerkgever : Bool) : Bool := doorWerkgever && bij == .raad .ondernemingsraad

/-- **De derde zin van lid 4 voegt niets toe.** Elke secretaris die zij beschermt, was al beschermd door de tweede zin, die ook de personeelsvertegenwoordiging noemt. -/
theorem art7_670_lid4_dubbeleZin (bij : Medezeggenschapsplaats) (d : Bool) : (art7_670_lid4_secretarisDerdeZin bij d = true → art7_670_lid4_secretarisTweedeZin bij d = true) ∧
    art7_670_lid4_secretarisTweedeZin .personeelsvertegenwoordiging true = true ∧ art7_670_lid4_secretarisDerdeZin .personeelsvertegenwoordiging true = false := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  simp only [art7_670_lid4_secretarisDerdeZin, Bool.and_eq_true] at h
  simp [art7_670_lid4_secretarisTweedeZin, h.1, h.2]

/-! ## De twee verboden (art. 7:670 lid 4 en 10) -/

/-- Wat iemand bij de medezeggenschap is. -/
@[artikel "7:670" 4, artikel "7:670" 10]
inductive Medezeggenschapshoedanigheid where
  | lid
  /-- Geplaatst op een kandidatenlijst. -/
  | kandidaat
  /-- `doorWerkgever`: de werkgever heeft hem toegevoegd. -/
  | secretaris (doorWerkgever : Bool)
  deriving DecidableEq, Repr

/-- Een band van een werknemer met de medezeggenschap, met de tijd waarin hij lid, kandidaat of secretaris is. -/
@[artikel "7:670" 4, artikel "7:670" 10]
structure Medezeggenschapsband where
  plaats : Medezeggenschapsplaats
  als : Medezeggenschapshoedanigheid := .lid
  tijd : Beschermingstijd
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 4: kan de werkgever op dag `op` niet opzeggen, omdat de werknemer lid is, of een toegevoegde secretaris? -/
@[artikel "7:670" 4]
def Medezeggenschapsband.lid4 (b : Medezeggenschapsband) (op : Dag) : Bool := b.tijd.omvat op && match b.als with
  | .lid => b.plaats.onderLid4
  | .kandidaat => false
  | .secretaris door => art7_670_lid4_secretarisTweedeZin b.plaats door || art7_670_lid4_secretarisDerdeZin b.plaats door

/-- Art. 7:670 lid 10 onder a en b: kan de werkgever op dag `op` niet opzeggen, omdat hij kandidaat is, "korter dan twee jaar geleden lid is geweest" of in een voorbereidingscommissie zit? -/
@[artikel "7:670" 10]
def Medezeggenschapsband.lid10 (b : Medezeggenschapsband) (op : Dag) : Bool := match b.als with
  | .kandidaat => b.tijd.omvat op && b.plaats.metKandidatenlijst
  | .lid => (b.tijd.omvat op && b.plaats.voorbereidend) || (b.plaats.gewezenOnderLid10 && b.tijd.totEnMet.any fun e => decide (e < op) && decide (op ≤ termijnEinde e 2))
  | .secretaris _ => false

/-- Wat een werknemer voor de Arbeidsomstandighedenwet doet. -/
@[artikel "7:670" 10]
inductive Arbofunctie where
  /-- "als deskundige werknemer als bedoeld in artikel 13, leden 1 en 2": de preventiemedewerker, bij deze vorm van bijstand. -/
  | preventiemedewerker (bijstand : Bijstandverlener)
  /-- "als deskundige persoon als bedoeld in artikel 14, lid 1", zoals een bedrijfsarts in dienst. -/
  | deskundigePersoon (d : Arbodeskundige)
  deriving DecidableEq, Repr

/-- Art. 7:670 lid 10 onder c: is hij in deze functie beschermd? Lid 1 en 2 van art. 13 gaan over eigen deskundige werknemers, alleen of samen met anderen. -/
@[artikel "7:670" 10]
def Arbofunctie.beschermd : Arbofunctie → Bool
  | .preventiemedewerker bijstand => bijstand == .eigenWerknemers || bijstand == .gemengd
  | .deskundigePersoon d => d.bevoegd

/-- **Een lid van de ondernemingsraad is beschermd zolang hij lid is en nog twee jaar daarna.** De dag na zijn aftreden neemt lid 10 het over van lid 4, zonder gat. Wie op 31 mei 2024 aftrad, is tot en met 31 mei 2026 beschermd. -/
theorem art7_670_lid4_lid10_tweeJaar : let b : Medezeggenschapsband := { plaats := .raad .ondernemingsraad, tijd := ⟨Datum.nr ⟨2021, 6, 1⟩, some (Datum.nr ⟨2024, 5, 31⟩)⟩ }
    let v (op : Datum) := (b.lid4 op.nr, b.lid10 op.nr)
    v ⟨2021, 5, 31⟩ = (false, false) ∧ v ⟨2021, 6, 1⟩ = (true, false) ∧ v ⟨2024, 5, 31⟩ = (true, false) ∧ v ⟨2024, 6, 1⟩ = (false, true) ∧ v ⟨2026, 5, 31⟩ = (false, true) ∧ v ⟨2026, 6, 1⟩ = (false, false) := by decide +kernel

/-- **Niet elke commissie geeft dezelfde bescherming.** Een lid van een vaste commissie valt onder lid 4, een lid van een voorbereidingscommissie alleen onder lid 10; na afloop zijn beiden nog twee jaar beschermd. Een onderdeelcommissie bestaat alleen bij de ondernemingsraad. -/
theorem art7_670_commissies (r : Medezeggenschapsraad) (d : Dag) : let b (s : Commissiesoort) (e : Option Dag) : Medezeggenschapsband := { plaats := .commissie r s, tijd := ⟨d, e⟩ }
    (b .vast none).lid4 d = true ∧ (b .vast none).lid10 d = false ∧ (b .voorbereiding none).lid4 d = false ∧ (b .voorbereiding none).lid10 d = true ∧ ((b .onderdeel none).lid4 d = true ↔ r = .ondernemingsraad) ∧
    (b .vast none).plaats.gewezenOnderLid10 = true ∧ (b .voorbereiding none).plaats.gewezenOnderLid10 = true := by
  cases r <;> simp [Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, Beschermingstijd.omvat, Medezeggenschapsplaats.onderLid4, Medezeggenschapsplaats.voorbereidend, Medezeggenschapsplaats.gewezenOnderLid10]

/-- **Een kandidaat is beschermd zolang hij op de lijst staat, en een secretaris zolang hij dat is.** Dat geldt alleen voor een lijst voor de ondernemingsraad of de personeelsvertegenwoordiging, en alleen voor een secretaris die de werkgever heeft toegevoegd. Daarna houdt het op: de twee jaren zijn er alleen voor leden. -/
theorem art7_670_kandidaatEnSecretaris (d e : Dag) (h : d ≤ e) : let b (p : Medezeggenschapsplaats) (a : Medezeggenschapshoedanigheid) : Medezeggenschapsband := { plaats := p, als := a, tijd := ⟨d, some e⟩ }
    (b (.raad .ondernemingsraad) .kandidaat).lid10 e = true ∧ (b .personeelsvertegenwoordiging .kandidaat).lid10 e = true ∧ (b (.raad .centraleOndernemingsraad) .kandidaat).lid10 e = false ∧ (b (.raad .ondernemingsraad) .kandidaat).lid10 (e + 1) = false ∧
    (b (.raad .ondernemingsraad) .kandidaat).lid4 e = false ∧ (b (.raad .ondernemingsraad) (.secretaris true)).lid4 e = true ∧ (b .personeelsvertegenwoordiging (.secretaris true)).lid4 e = true ∧
    (b (.raad .ondernemingsraad) (.secretaris false)).lid4 e = false ∧ (b (.raad .groepsondernemingsraad) (.secretaris true)).lid4 e = false ∧ (b (.raad .ondernemingsraad) (.secretaris true)).lid4 (e + 1) = false ∧
    (b (.raad .ondernemingsraad) (.secretaris true)).lid10 (e + 1) = false := by
  have n : ¬ e + 1 ≤ e := Nat.not_succ_le_self e
  simp [Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, Beschermingstijd.omvat, Medezeggenschapsplaats.metKandidatenlijst, art7_670_lid4_secretarisTweedeZin, art7_670_lid4_secretarisDerdeZin, h, n]

/-- **Wie namens de werknemers in de raad van toezicht van een SE zit, is alleen tijdens die functie beschermd.** Lid 10 noemt hem niet, een gewezen lid van de SE-ondernemingsraad wel. -/
theorem art7_670_lid10_vennootschapsorgaan (g : EuropeseMedezeggenschap) (h : g ≠ .eor) : let p := Medezeggenschapsplaats.europees g
    (p .inVennootschapsorgaan).onderLid4 = true ∧ (p .inVennootschapsorgaan).gewezenOnderLid10 = false ∧ (p (.raadslid .nederlands)).gewezenOnderLid10 = true ∧ (p .onderhandelaar).gewezenOnderLid10 = true ∧ (p .andereWijze).gewezenOnderLid10 = true ∧
    (Medezeggenschapsplaats.europees .eor .inVennootschapsorgaan).onderLid4 = false := by cases g <;> simp_all <;> decide

/-- **Ook een SE-ondernemingsraad uit een andere lidstaat telt mee**, mits die is ingesteld naar de regels die de richtlijn omzetten. Dat is ook zo bij een SCE en bij een gewone Europese ondernemingsraad. -/
theorem art7_670_lid12_lid13_andereLidstaat : let p (g : EuropeseMedezeggenschap) (o : Bool) := Medezeggenschapsplaats.europees g (.raadslid (.andereLidstaat o))
    [EuropeseMedezeggenschap.se, .sce, .eor].map (fun g => ((p g true).onderLid4, (p g true).gewezenOnderLid10, (p g false).onderLid4)) = [(true, true, false), (true, true, false), (true, true, false)] := by decide

/-- **De preventiemedewerker en de bedrijfsarts in dienst kan de werkgever niet opzeggen.** Een adviseur van buiten, een directeur die het zelf doet en iemand zonder certificaat hebben die bescherming niet. -/
theorem art7_670_lid10_arbo : (Arbofunctie.preventiemedewerker .eigenWerknemers).beschermd = true ∧ (Arbofunctie.preventiemedewerker .gemengd).beschermd = true ∧ (Arbofunctie.preventiemedewerker .extern).beschermd = false ∧
    (Arbofunctie.preventiemedewerker .werkgeverZelf).beschermd = false ∧ (Arbofunctie.deskundigePersoon ⟨false, true⟩).beschermd = true ∧ (Arbofunctie.deskundigePersoon ⟨true, false⟩).beschermd = true ∧ (Arbofunctie.deskundigePersoon ⟨false, false⟩).beschermd = false := by decide

/-! ## Naast de Wet op de ondernemingsraden -/

/-- Geldt art. 21 Wet op de ondernemingsraden voor dit orgaan? Voor de ondernemingsraad zelf, en via art. 34 lid 6 en 7, 35c lid 3 en 35d lid 2 van die wet ook voor de centrale raad, de groepsraad en de personeelsvertegenwoordiging. -/
@[artikel "7:670" 4, artikel "7:670" 10]
def Medezeggenschapsplaats.onderWor21 : Medezeggenschapsplaats → Bool
  | .raad .ondernemingsraad | .commissie .ondernemingsraad _ => true
  | .raad .centraleOndernemingsraad | .commissie .centraleOndernemingsraad _ => Orgaan.centraleRaad.geldt nr!"21"
  | .raad .groepsondernemingsraad | .commissie .groepsondernemingsraad _ => Orgaan.groepsraad.geldt nr!"21"
  | .personeelsvertegenwoordiging | .commissieVanPersoneelsvertegenwoordiging => Orgaan.personeelsvertegenwoordiging.geldt nr!"21" && Orgaan.kleinePersoneelsvertegenwoordiging.geldt nr!"21"
  | .europees .. => false

/-- De rol van art. 21 Wet op de ondernemingsraden die bij deze band hoort, op dag `op`. Wie nog moet aantreden, heeft nog geen rol; een gewezen secretaris houdt haar (lezing 6). Voor Europese medezeggenschap geldt dat artikel niet. -/
@[artikel "7:670" 4, artikel "7:670" 10]
def Medezeggenschapsband.rolInWor (b : Medezeggenschapsband) (op : Dag) : Medezeggenschapsrol :=
  let gewezen := !b.tijd.omvat op
  if op < b.tijd.van || !b.plaats.onderWor21 then .geen else match b.als, b.plaats with
  | .lid, .commissie .. | .lid, .commissieVanPersoneelsvertegenwoordiging => .commissielid gewezen
  | .lid, _ => .raadslid gewezen
  | .kandidaat, p => if p.metKandidatenlijst then .kandidaat gewezen else .geen
  | .secretaris true, .raad _ | .secretaris true, .personeelsvertegenwoordiging => .secretaris
  | .secretaris _, _ => .geen

/-- **Wie volgende maand lid wordt, is nog geen oud-lid.** Pas vanaf zijn eerste dag heeft hij een rol, en vanaf de dag na zijn laatste is hij gewezen lid. -/
theorem Medezeggenschapsband.rolInWor_dagen (s : Commissiesoort) : let b : Medezeggenschapsband := { plaats := .raad .ondernemingsraad, tijd := ⟨10, some 20⟩ }
    [9, 10, 20, 21].map b.rolInWor = [.geen, .raadslid false, .raadslid false, .raadslid true] ∧ [9, 10, 21].map { b with plaats := .commissie .ondernemingsraad s }.rolInWor = [.geen, .commissielid false, .commissielid true] ∧
    [9, 10, 21].map { b with als := .kandidaat }.rolInWor = [.geen, .kandidaat false, .kandidaat true] ∧ [9, 10, 21].map { b with als := .secretaris true }.rolInWor = [.geen, .secretaris, .secretaris] := by cases s <;> decide

/-- **Art. 21 geldt ook voor de centrale raad, de groepsraad en de personeelsvertegenwoordiging**, en voor een secretaris van die organen, ook nadat hij dat was. Een lijst voor de centrale raad bestaat niet: de ondernemingsraden kiezen haar leden. Voor een Europese ondernemingsraad geldt een andere wet. -/
theorem Medezeggenschapsband.rolInWor_organen (r : Medezeggenschapsraad) (s : Commissiesoort) (g : EuropeseMedezeggenschap) : let b (p : Medezeggenschapsplaats) (a : Medezeggenschapshoedanigheid) := Medezeggenschapsband.rolInWor { plaats := p, als := a, tijd := ⟨10, some 20⟩ }
    b (.raad r) .lid 15 = .raadslid false ∧ b (.raad r) .lid 21 = .raadslid true ∧ b (.commissie r s) .lid 15 = .commissielid false ∧ b .personeelsvertegenwoordiging .lid 21 = .raadslid true ∧ b .personeelsvertegenwoordiging .kandidaat 15 = .kandidaat false ∧
    b (.raad .centraleOndernemingsraad) .kandidaat 15 = .geen ∧ b (.raad r) (.secretaris true) 21 = .secretaris ∧ b .personeelsvertegenwoordiging (.secretaris true) 21 = .secretaris ∧ b (.raad r) (.secretaris false) 15 = .geen ∧
    b (.commissie r s) (.secretaris true) 15 = .geen ∧ b (.europees g .onderhandelaar) .lid 15 = .geen := by cases r <;> cases s <;> cases g <;> decide +kernel

/-- **Wie in een commissie van de personeelsvertegenwoordiging zit zonder zelf gekozen te zijn, kan worden opgezegd, maar niet om dat commissiewerk.** Voor een lid van een vaste commissie van de ondernemingsraad geldt ook het opzegverbod. -/
theorem art7_670_commissieVanPvt (d : Dag) : let b (p : Medezeggenschapsplaats) : Medezeggenschapsband := { plaats := p, tijd := ⟨d, some d⟩ }; let c := b .commissieVanPersoneelsvertegenwoordiging
    c.lid4 d = false ∧ c.lid10 d = false ∧ c.lid10 (d + 1) = false ∧ c.rolInWor d = .commissielid false ∧ c.rolInWor (d + 1) = .commissielid true ∧ (b (.commissie .ondernemingsraad .vast)).lid4 d = true ∧
    art21_verboden (c.rolInWor d) true true = true ∧ art21_verboden (c.rolInWor (d + 1)) true true = true ∧ art21_verboden (c.rolInWor d) true false = false := by
  have w : Medezeggenschapsplaats.commissieVanPersoneelsvertegenwoordiging.onderWor21 = true := by decide +kernel
  have n : ¬ d + 1 ≤ d := Nat.not_succ_le_self d
  have m : ¬ d + 1 < d := fun h => n (Nat.le_of_lt h)
  simp [Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, Medezeggenschapsband.rolInWor, Medezeggenschapsplaats.onderLid4, Medezeggenschapsplaats.gewezenOnderLid10, Medezeggenschapsplaats.voorbereidend, Beschermingstijd.omvat, art21_verboden, Medezeggenschapsrol.beschermd, w, n, m]

/-- **Wie het BW bij een ondernemingsraad, een personeelsvertegenwoordiging of een commissie tegen opzegging beschermt, beschermt de Wet op de ondernemingsraden ook tegen ander nadeel.** Andersom niet: een oud-kandidaat en wie de raad wil oprichten, mogen volgens art. 21 van die wet geen nadeel hebben, maar art. 7:670 verbiedt hun opzegging niet. `hg`: de laatste dag ligt niet voor de eerste. -/
theorem art7_670_en_wor21 (b : Medezeggenschapsband) (op : Dag) (hp : ∀ g r, b.plaats ≠ .europees g r) (hg : b.tijd.totEnMet.all (b.tijd.van ≤ ·) = true)
    (h : b.lid4 op = true ∨ b.lid10 op = true) :
    art21_verboden (b.rolInWor op) true true = true ∧
    (let oud : Medezeggenschapsband := { plaats := .raad .ondernemingsraad, als := .kandidaat, tijd := ⟨1, some 2⟩ }; art21_verboden (oud.rolInWor 3) true true = true ∧ oud.lid4 3 = false ∧ oud.lid10 3 = false) ∧
    art21_verboden .initiatiefnemer true true = true := by
  refine ⟨?_, by decide, rfl⟩
  have hv : ¬ op < b.tijd.van := by
    have o (x : b.tijd.omvat op = true) : b.tijd.van ≤ op := by simp only [Beschermingstijd.omvat, Bool.and_eq_true, decide_eq_true_eq] at x; exact x.1
    apply Nat.not_lt.2
    rcases h with h | h
    · simp only [Medezeggenschapsband.lid4, Bool.and_eq_true] at h; exact o h.1
    · cases ha : b.als <;> simp only [Medezeggenschapsband.lid10, ha, Bool.or_eq_true, Bool.and_eq_true] at h
      · rcases h with h | h
        · exact o h.1
        · have hx := h.2
          cases he : b.tijd.totEnMet <;> simp only [he, Option.any_none, Option.any_some, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
          simp only [he, Option.all_some, decide_eq_true_eq] at hg
          exact Nat.le_trans hg (Nat.le_of_lt hx.1)
      · exact o h.1
      · exact absurd h (by decide)
  have hw : b.plaats.onderWor21 = true := by
    cases hq : b.plaats with
    | raad r => cases r <;> decide +kernel
    | commissie r s => cases r <;> cases s <;> decide +kernel
    | personeelsvertegenwoordiging => decide +kernel
    | commissieVanPersoneelsvertegenwoordiging => decide +kernel
    | europees g r => exact absurd hq (hp g r)
  obtain ⟨p, a, t⟩ := b
  simp only at hv hw hp
  cases a <;> cases p <;>
    simp_all [Medezeggenschapsband.rolInWor, Medezeggenschapsband.lid4, Medezeggenschapsband.lid10, art21_verboden, Medezeggenschapsrol.beschermd, art7_670_lid4_secretarisTweedeZin, art7_670_lid4_secretarisDerdeZin]

end Wetgeving.BurgerlijkWetboek
