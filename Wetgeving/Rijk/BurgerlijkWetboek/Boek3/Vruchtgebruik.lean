import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 3, titel 8: vruchtgebruik (art. 3:201–3:226)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De vruchtgebruiker gebruikt andermans goed en houdt de vruchten; de hoofdgerechtigde blijft eigenaar. `Vruchtgebruikhandeling.bevoegd` geeft wie wat mag. Art. 3:204 is vervallen. Het bewind van art. 3:221 lid 3 verwijst naar Boek 4 (`Boek4/TestamentairBewind.lean`); zie `Geleendbewind` in `Samenhang/ErfrechtEnGemeenschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Ontstaan en einde (art. 3:201–3:203) -/

/-- Hoe vruchtgebruik ontstaat (art. 3:202). -/
@[artikel "3:202"]
inductive OntstaanVruchtgebruik where
  | vestiging
  | verjaring
  deriving DecidableEq, Repr

/-- Art. 3:201: wat het recht geeft op goederen van een ander: gebruik en vruchten. Op je eigen goed kan het dus niet. -/
@[artikel "3:201"]
def art3_201_mogelijk (eigenaar vruchtgebruiker : String) : Bool := eigenaar != vruchtgebruiker

/-- Een vruchtgebruiker en wanneer zijn recht zou eindigen (art. 3:203 lid 2 en 3). -/
@[artikel "3:203" 2, artikel "3:203" 3]
inductive Vruchtgebruiker where
  /-- Een mens; `overleden`: de dag van zijn dood. -/
  | mens (overleden : Option Dag)
  /-- Een rechtspersoon; `ontbonden`: de dag van ontbinding. -/
  | rechtspersoon (ontbonden : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 3:203 lid 2 en 3: de dag waarop het recht uiterlijk eindigt; `none` zolang de vruchtgebruiker leeft. `afgesproken`: een kortere duur mag, een langere niet. -/
@[artikel "3:203" 2, artikel "3:203" 3]
def Vruchtgebruiker.einde (v : Vruchtgebruiker) (gevestigd : Dag) (afgesproken : Option Dag := none) : Option Dag :=
  let wet : Option Dag := match v with
    | .mens d => d
    | .rechtspersoon d => some (d.elim (jarenLater gevestigd 30) (min (jarenLater gevestigd 30)))
  match wet, afgesproken with
  | some a, some b => some (min a b)
  | a, b => a.or b

/-- **Een stichting houdt vruchtgebruik nooit langer dan dertig jaar**, ook niet als iets anders is afgesproken. -/
theorem art3_203_dertigJaar (o a : Option Dag) (g e : Dag) (h : (Vruchtgebruiker.rechtspersoon o).einde g a = some e) : e ≤ jarenLater g 30 := by
  cases o <;> cases a <;> simp only [Vruchtgebruiker.einde, Option.elim, Option.or, Option.some.injEq] at h <;> subst h
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

/-- **"Vruchtgebruik voor vijftig jaar" eindigt toch bij de dood**, en gaat niet over op de erfgenamen. -/
theorem art3_203_dood (g d a : Dag) (h : d ≤ a) : (Vruchtgebruiker.mens (some d)).einde g (some a) = some d := by simp [Vruchtgebruiker.einde, Nat.min_eq_left h]

/-- Art. 3:203 lid 1: bij opvolging moeten ook de latere vruchtgebruikers bij de vestiging al bestaan. -/
@[artikel "3:203" 1]
def art3_203_vestigingMogelijk (bijOpvolging : Bool) (latereBestaanAl : List Bool) : Bool := !bijOpvolging || latereBestaanAl.all id

/-- Art. 3:203 lid 2: valt een van meer vruchtgebruikers weg, dan groeien de aandelen van de anderen naar evenredigheid, tenzij anders bepaald. `over`: de aandelen van wie overblijven; `weg`: het vrijgekomen aandeel. -/
@[artikel "3:203" 2]
def aanwas (over : List Nat) (weg : Nat) : List Nat := (over.zip (evenredig weg over)).map fun (a, b) => a + b

/-- Van drie met 50, 25 en 25 procent sterft de laatste: de anderen krijgen er 16 en 8 bij; het recht zelf blijft bestaan tot de laatste wegvalt. -/
theorem art3_203_aanwas : aanwas [50, 25] 25 = [66, 33] ∧ aanwas [50, 50] 100 = [100, 100] := by decide

/-! ## Beschrijving, zekerheid en verzekering (art. 3:205, 3:206 en 3:209) -/

/-- Hoe de goederen zijn beschreven (art. 3:205 lid 1). -/
@[artikel "3:205" 1]
inductive Boedelbeschrijving where
  | geen
  /-- Notarieel, met de hoofdgerechtigde erbij of na behoorlijke oproeping. -/
  | notarieel (hoofdgerechtigdeAanwezigOfOpgeroepen : Bool)
  /-- Onderhands: alleen als hij erbij was en over de bewaring een regeling is getroffen. -/
  | onderhands (hoofdgerechtigdeAanwezig bewaringGeregeld : Bool)
  /-- Een bewind leidde al tot een voldoende beschrijving of verplicht daartoe. -/
  | doorBewind
  deriving DecidableEq, Repr

@[artikel "3:205" 1]
def Boedelbeschrijving.voldoet : Boedelbeschrijving → Bool
  | .geen => false
  | .notarieel b => b
  | .onderhands a b => a && b
  | .doorBewind => true

/-- Art. 3:205 lid 3: zolang de beschrijving er niet is, mag de hoofdgerechtigde levering en afgifte opschorten. Lid 5: vrijstelling (`vrijgesteld`) kan niet en maakt dus niets uit. -/
@[artikel "3:205" 3, artikel "3:205" 5]
def art3_205_magOpschorten (b : Boedelbeschrijving) (_vrijgesteld : Bool) : Bool := !b.voldoet

/-- **Een testament kan de weduwe vrijstellen van zekerheid, maar niet van de boedelbeschrijving** (art. 3:205 lid 5 en 3:206 lid 1). -/
theorem art3_205_geenVrijstelling (v : Bool) : art3_205_magOpschorten .geen v = true := rfl

/-- Wat er in de beschrijving en de jaarlijkse opgave staat (art. 3:205 lid 2 en 4). -/
@[artikel "3:205" 2, artikel "3:205" 4]
inductive Opgaveonderdeel where
  /-- Lid 2: bijzonderheden over de toestand van de zaken, op wens van een van beiden. -/
  | toestand
  /-- Lid 4: goederen die er niet meer zijn. -/
  | nietMeerAanwezig
  /-- Lid 4: wat ervoor in de plaats kwam. -/
  | inDePlaatsGekomen
  /-- Lid 4: voordelen die geen vruchten zijn. -/
  | voordelenGeenVruchten
  deriving DecidableEq, Repr

/-- Art. 3:205 lid 4: is de jaarlijkse ondertekende opgave verschuldigd? -/
@[artikel "3:205" 4]
def art3_205_opgaveVerschuldigd (vorige op : Dag) : Bool := decide (jarenLater vorige 1 ≤ op)

/-- Art. 3:205 lid 6: wie de kosten van beschrijving en opgave betaalt: de vruchtgebruiker, tenzij anders bepaald. -/
@[artikel "3:205" 6]
def art3_205_kostenVruchtgebruiker (andersBepaald : Bool) : Bool := !andersBepaald

/-- Art. 3:206: moet de vruchtgebruiker zekerheid stellen? Is hij vrijgesteld, dan mag de hoofdgerechtigde elk jaar de zaken zien; bij geld en waardepapier volstaat meestal een bankverklaring. -/
@[artikel "3:206" 1, artikel "3:206" 2]
inductive Waarborg where
  | zekerheid
  | jaarlijksTonen
  /-- Een bewind beveiligt de hoofdgerechtigde al. -/
  | geen
  deriving DecidableEq, Repr

@[artikel "3:206" 1, artikel "3:206" 2]
def art3_206_waarborg (vrijgesteld voldoendeBeveiligdDoorBewind : Bool) : Waarborg := if vrijgesteld then .jaarlijksTonen else if voldoendeBeveiligdDoorBewind then .geen else .zekerheid

/-- Art. 3:209 lid 1: moet hij dit gevaar verzekeren? Een gebouw altijd tegen brand; verder wat gebruikelijk is. Doet hij het niet, dan kan de hoofdgerechtigde het doen op zijn kosten (lid 2). -/
@[artikel "3:209" 1, artikel "3:209" 2]
def art3_209_verzekeren (gebouwTegenBrand gebruikelijk : Bool) : Bool := gebouwTegenBrand || gebruikelijk

/-! ## Wie mag wat (art. 3:207–3:219) -/

/-- Wat iemand met een goed in vruchtgebruik wil doen. -/
@[artikel "3:207" 1, artikel "3:207" 2, artikel "3:208" 1, artikel "3:210" 1, artikel "3:210" 2, artikel "3:212" 1, artikel "3:212" 3, artikel "3:217" 1, artikel "3:217" 2, artikel "3:218", artikel "3:219"]
inductive Vruchtgebruikhandeling where
  /-- Art. 3:207 lid 1: gebruiken of verbruiken volgens de regels van de vestiging of, zonder regels, de aard en plaatselijke gewoonten. -/
  | gebruiken (volgensRegelsOfAard : Bool)
  /-- Art. 3:207 lid 2: goed beheer. -/
  | beheren
  /-- Art. 3:208 lid 1: de bestemming van een zaak veranderen. -/
  | bestemmingWijzigen
  /-- Art. 3:210 lid 1: een vordering innen. -/
  | innen
  /-- Art. 3:210 lid 2: een overeenkomst ontbinden of opzeggen. -/
  | ontbindenOfOpzeggen (dienstigAanBeheer : Bool)
  /-- Art. 3:212: vervreemden. `bestemdVoorVervreemding`: zoals winkelvoorraad. -/
  | vervreemden (bestemdVoorVervreemding : Bool)
  /-- Art. 3:212 lid 3: bezwaren. -/
  | bezwaren
  /-- Art. 3:217: verhuren of verpachten. `onroerendEnNietVerhuurd`: een onroerende zaak die bij de vestiging niet verhuurd was. -/
  | verhuren (onroerendEnNietVerhuurd : Bool)
  /-- Art. 3:218: procederen over beider recht, als de ander op tijd wordt opgeroepen. -/
  | procederen (anderOpgeroepen : Bool)
  /-- Art. 3:219: stemmen, zoals op aandelen (Boek 2 en Boek 5 hebben eigen regels). `erfrechtelijk`: het vruchtgebruik van art. 4:19 of 4:21. -/
  | stemmen (erfrechtelijk : Bool)
  /-- Al het andere (art. 3:207 lid 2, tweede zin). -/
  | overig
  deriving DecidableEq, Repr

/-- Wat er bij de vestiging is bepaald of later is toegestaan. -/
structure Vruchtgebruikvoorwaarden where
  /-- Toestemming van de hoofdgerechtigde of machtiging van de kantonrechter. -/
  toestemmingOfMachtiging : Bool := false
  /-- Art. 3:212 lid 2 en 3:217 lid 2: bij de vestiging is de ruimere bevoegdheid gegeven. -/
  ruimereBevoegdheid : Bool := false
  /-- Bij de vestiging is deze handeling uitgesloten. -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Mag de vruchtgebruiker het alleen? Het beheer van art. 3:207 lid 2 kan niet worden uitgesloten, omdat die zin geen "tenzij" kent. -/
@[artikel "3:207" 1, artikel "3:207" 2, artikel "3:208" 1, artikel "3:210" 1, artikel "3:210" 2, artikel "3:212" 1, artikel "3:212" 2, artikel "3:212" 3, artikel "3:217" 1, artikel "3:217" 2, artikel "3:218", artikel "3:219"]
def Vruchtgebruikhandeling.bevoegd (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden := {}) : Bool := match h with
  | .gebruiken b => b
  | .beheren => true
  | .bestemmingWijzigen | .bezwaren => v.toestemmingOfMachtiging || v.ruimereBevoegdheid
  | .innen => !v.uitgesloten
  | .ontbindenOfOpzeggen b => !v.uitgesloten && (b || v.ruimereBevoegdheid)
  | .vervreemden b => b || v.toestemmingOfMachtiging || v.ruimereBevoegdheid
  | .verhuren b => !v.uitgesloten && (!b || v.toestemmingOfMachtiging || v.ruimereBevoegdheid)
  | .procederen b => b
  | .stemmen e => if e then !v.uitgesloten else v.ruimereBevoegdheid
  | .overig => false

/-- **De weduwe met vruchtgebruik van het huis mag het niet verkopen en ook niet voor het eerst verhuren, maar wel de winkelvoorraad verkopen.** -/
theorem art3_212_weduwe : (Vruchtgebruikhandeling.vervreemden false).bevoegd = false ∧ (Vruchtgebruikhandeling.verhuren true).bevoegd = false ∧ (Vruchtgebruikhandeling.vervreemden true).bevoegd = true := by decide

/-- **Bij het erfrechtelijke vruchtgebruik kan de langstlevende meestemmen op de aandelen, bij ander vruchtgebruik stemt alleen de hoofdgerechtigde.** -/
theorem art3_219_langstlevende : (Vruchtgebruikhandeling.stemmen true).bevoegd = true ∧ (Vruchtgebruikhandeling.stemmen false).bevoegd = false := by decide

/-- Art. 3:207 lid 3: tegenover de hoofdgerechtigde de zorg van een goed vruchtgebruiker, ook bij wat hij mag. -/
@[artikel "3:207" 3]
def art3_207_schendtZorg (alsGoedVruchtgebruiker : Bool) : Bool := !alsGoedVruchtgebruiker

/-- Art. 3:208 lid 2: aangebrachte veranderingen weghalen mag, tijdens en na het vruchtgebruik, als de oude toestand terugkomt en de akte niets anders bepaalt. -/
@[artikel "3:208" 2]
def art3_208_wegnemen (akteAnders oudeToestandHersteld : Bool) : Bool := !akteAnders && oudeToestandHersteld

/-- Art. 3:210 lid 3: de hoofdgerechtigde kan alleen innen, ontbinden of opzeggen met toestemming van de vruchtgebruiker of machtiging van de kantonrechter. Beroep daartegen kan niet. -/
@[artikel "3:210" 3]
def art3_210_hoofdgerechtigdeBevoegd (toestemmingOfMachtiging : Bool) : Bool := toestemmingOfMachtiging

/-- **De schuldenaar van een vordering in vruchtgebruik moet aan de vruchtgebruiker betalen, niet aan de schuldeiser zelf.** -/
theorem art3_210_innen : Vruchtgebruikhandeling.innen.bevoegd = true ∧ art3_210_hoofdgerechtigdeBevoegd false = false := by decide

/-- Art. 3:211: soortzaken die alleen naar soort zijn aangeduid, blijven van de hoofdgerechtigde; de vruchtgebruiker houdt ze gescheiden van zijn eigen vermogen. -/
@[artikel "3:211" 1, artikel "3:211" 2]
def art3_211_blijftVanHoofdgerechtigde (_alleenNaarSoort : Bool) : Bool := true

/-- Art. 3:212 lid 3: de kantonrechter machtigt alleen als het een van beiden dient en de ander niet schaadt. -/
@[artikel "3:212" 3]
def art3_212_machtiging (dientVruchtgebruikerOfHoofdgerechtigde schaadtAnder : Bool) : Bool := dientVruchtgebruikerOfHoofdgerechtigde && !schaadtAnder

/-- Wat er tijdens het vruchtgebruik binnenkomt (art. 3:213 en 3:216). -/
@[artikel "3:213" 1, artikel "3:213" 2, artikel "3:216"]
inductive Ontvangst where
  /-- Art. 3:216: een vrucht die tijdens het vruchtgebruik is afgescheiden of opeisbaar werd. -/
  | vrucht (soort : Vruchtsoort) (afgescheiden opeisbaar : Bool)
  /-- Art. 3:213 lid 1: wat in de plaats komt van een goed: koopprijs, een geïnde vordering, een schadevergoeding. -/
  | inDePlaats
  /-- Art. 3:213 lid 2: een voordeel dat geen vrucht is, zoals een bonusaandeel. -/
  | voordeelGeenVrucht
  deriving DecidableEq, Repr

/-- Van wie is het? `true`: van de vruchtgebruiker. Anders is het van de hoofdgerechtigde, met het vruchtgebruik erop. -/
@[artikel "3:213" 1, artikel "3:213" 2, artikel "3:216"]
def Ontvangst.vanVruchtgebruiker : Ontvangst → Bool
  | .vrucht s a o => s.zelfstandig a o
  | .inDePlaats | .voordeelGeenVrucht => false

/-- **De huur is voor de vruchtgebruiker, de verkoopprijs niet**: die wordt van de hoofdgerechtigde, en de vruchtgebruiker houdt er alleen de rente van. -/
theorem art3_213_huurEnPrijs : (Ontvangst.vrucht .burgerlijk false true).vanVruchtgebruiker = true ∧ Ontvangst.inDePlaats.vanVruchtgebruiker = false := by decide

/-- Art. 3:214: geld wordt in overleg vruchtdragend belegd of voor de andere goederen besteed. Wie bij een geschil beslist: de aangewezen persoon of anders de kantonrechter, zonder beroep. -/
@[artikel "3:214" 1, artikel "3:214" 2]
def art3_214_beslisser (aangewezen : Option String) : String := aangewezen.getD "kantonrechter"

/-- Art. 3:215 lid 1: bij de bevoegdheid om te vervreemden en verteren: wat moet terug bij het einde. Wie niet bewijst dat iets verteerd of door toeval verdwenen is, moet het afgeven. -/
@[artikel "3:215" 1]
def art3_215_terugTeGeven (gegeven bewezenVerteerd bewezenToevalVerloren : Nat) : Nat := gegeven - (bewezenVerteerd + bewezenToevalVerloren)

/-- **Geen bonnetjes, dan alles terug.** -/
theorem art3_215_geenBewijs (g : Nat) : art3_215_terugTeGeven g 0 0 = g := rfl

/-- Art. 3:215 lid 2 en 3: mag de vruchtgebruiker verteren of weggeven? Met de bevoegdheid, en met toestemming van wie daarvoor is aangewezen of de bewindvoerder. Schenken alleen gebruikelijke kleine geschenken. -/
@[artikel "3:215" 2, artikel "3:215" 3]
def art3_215_mag (bevoegdheidVerteren vereisteToestemmingGekregen : Bool) (schenking gebruikelijkKlein : Bool) : Bool :=
  bevoegdheidVerteren && (if schenking then gebruikelijkKlein else vereisteToestemmingGekregen)

/-- Een huur of pacht die de vruchtgebruiker sloot (art. 3:217 lid 3). -/
@[artikel "3:217" 3, artikel "3:217" 4, artikel "3:217" 5]
inductive Huursoort where
  /-- Een gewone huur; `langerDanGebruik`: langer dan het plaatselijk gebruik. -/
  | gewoon (langerDanGebruik : Bool)
  /-- Bedrijfsruimte: hoogstens vijf jaar. -/
  | bedrijfsruimte (jaren : Nat)
  /-- Een hoeve: hoogstens twaalf jaar. -/
  | hoeve (jaren : Nat)
  /-- Los land: hoogstens zes jaar. -/
  | losLand (jaren : Nat)
  deriving DecidableEq, Repr

@[artikel "3:217" 3]
def Huursoort.teLang : Huursoort → Bool
  | .gewoon b => b
  | .bedrijfsruimte n => decide (5 < n)
  | .hoeve n => decide (12 < n)
  | .losLand n => decide (6 < n)

/-- Art. 3:217 lid 3–5: moet de hoofdgerechtigde de huur na het einde voortzetten? `toegestemd`: met zijn toestemming aangegaan. `termijnVerstreken`: de huurder stelde een redelijke termijn en hij zweeg. `hoofdverblijf`: woonruimte waar de huurder woont (art. 7:271–7:277, zie `Samenhang/HuurNaErfpacht.lean`).
Dan moet hij altijd door. -/
@[artikel "3:217" 3, artikel "3:217" 4, artikel "3:217" 5]
def art3_217_gestandDoen (bevoegdAangegaan toegestemd ongewoneBezwarendeVoorwaarden termijnVerstreken hoofdverblijf : Bool) (h : Huursoort) : Bool :=
  hoofdverblijf || (bevoegdAangegaan && (toegestemd || termijnVerstreken || !(h.teLang || ongewoneBezwarendeVoorwaarden)))

/-- **Een huurder die in het huis woont, mag blijven als de vruchtgebruiker sterft, zelfs als die niet mocht verhuren.** Art. 3:217 lid 5 gaat over iedereen voor wie de hoofdgerechtigde "volgens de vorige leden" niet gebonden is. -/
theorem art3_217_woonruimte (b t o v : Bool) (h : Huursoort) : art3_217_gestandDoen b t o v true h = true := rfl

/-- **Een winkel voor tien jaar verhuurd bindt de eigenaar niet, voor vijf jaar wel.** -/
theorem art3_217_winkel : art3_217_gestandDoen true false false false false (.bedrijfsruimte 10) = false ∧ art3_217_gestandDoen true false false false false (.bedrijfsruimte 5) = true := by decide

/-! ## Lasten, misstanden, overdracht en einde (art. 3:220–3:225) -/

/-- Een last of herstelling (art. 3:220). -/
@[artikel "3:220" 1]
inductive Last where
  | gewoneLastOfHerstelling
  | buitengewoneHerstelling
  deriving DecidableEq, Repr

/-- Art. 3:220 lid 1: is dit voor de vruchtgebruiker? Buitengewone herstellingen moet hij melden, zodat de hoofdgerechtigde ze kan doen. -/
@[artikel "3:220" 1]
def Last.voorVruchtgebruiker : Last → Bool
  | .gewoneLastOfHerstelling => true
  | .buitengewoneHerstelling => false

/-- Art. 3:220 lid 1, laatste zin: de hoofdgerechtigde is tot geen enkele herstelling verplicht. -/
@[artikel "3:220" 1]
def Last.hoofdgerechtigdeVerplicht : Last → Bool := fun _ => false

/-- **Een dak dat instort hoeft niemand te herstellen.** De vruchtgebruiker moet het alleen melden, de hoofdgerechtigde hoeft niets. -/
theorem art3_220_dak : Last.buitengewoneHerstelling.voorVruchtgebruiker = false ∧ Last.buitengewoneHerstelling.hoofdgerechtigdeVerplicht = false := ⟨rfl, rfl⟩

/-- Art. 3:220 lid 2: krijgt de hoofdgerechtigde een deel van de vruchten, dan draagt hij naar evenredigheid bij. -/
@[artikel "3:220" 2]
def art3_220_bijdrageHoofdgerechtigde (kosten deelVruchten alleVruchten : Nat) : Nat := kosten * deelVruchten / alleVruchten

/-- Wat de rechtbank bij ernstig tekortschieten kan doen (art. 3:221). -/
@[artikel "3:221" 1, artikel "3:221" 2, artikel "3:221" 3]
inductive Ingreep where
  | beheerAanHoofdgerechtigde
  | bewind
  /-- Lid 2: voorlopig, tijdens het geding. -/
  | voorlopigBewind
  deriving DecidableEq, Repr

/-- Art. 3:221: welke ingreep mogelijk is. De rechtbank kan er voorschriften bij geven; opheffen kan op verzoek van een van beiden of door een gezamenlijk besluit (lid 3). -/
@[artikel "3:221" 1, artikel "3:221" 2, artikel "3:221" 3]
def Ingreep.mogelijk (ernstigTekortgeschoten gedingLoopt : Bool) : Ingreep → Bool
  | .voorlopigBewind => gedingLoopt
  | _ => ernstigTekortgeschoten

/-- Art. 3:222: bij vruchtgebruik van een heel vermogen: wie betaalde een schuld eruit, en wanneer krijgt hij het terug? `true`: meteen (met rente). Hetzelfde geldt voor buitengewone lasten op bepaalde goederen (lid 2). -/
@[artikel "3:222" 1, artikel "3:222" 2]
def art3_222_meteenTerug (betaaldDoorHoofdgerechtigde : Bool) : Bool := betaaldDoorHoofdgerechtigde

/-- Een overgedragen vruchtgebruik (art. 3:223): het recht duurt niet langer dan bij de oude vruchtgebruiker, en die blijft hoofdelijk aansprakelijk. -/
@[artikel "3:223"]
structure OvergedragenVruchtgebruik where
  oorspronkelijk : Vruchtgebruiker
  gevestigd : Dag
  voorwaarden : Vruchtgebruikvoorwaarden
  deriving DecidableEq, Repr

/-- De dag waarop het bij de koper eindigt: de dood van de verkoper telt, niet die van de koper. -/
@[artikel "3:223"]
def OvergedragenVruchtgebruik.einde (o : OvergedragenVruchtgebruik) : Option Dag := o.oorspronkelijk.einde o.gevestigd

/-- De ruimere bevoegdheid om te vervreemden of verteren gaat niet mee. -/
@[artikel "3:223"]
def OvergedragenVruchtgebruik.voorwaardenVerkrijger (o : OvergedragenVruchtgebruik) : Vruchtgebruikvoorwaarden := { o.voorwaarden with ruimereBevoegdheid := false }

/-- **Wie een vruchtgebruik koopt, koopt een recht op andermans leven**, en mag nooit bezwaren zonder toestemming, ook al mocht de verkoper dat. -/
theorem art3_223_koper (o : OvergedragenVruchtgebruik) (d : Dag) (h : o.oorspronkelijk = .mens (some d)) (ht : o.voorwaarden.toestemmingOfMachtiging = false) :
    o.einde = some d ∧ Vruchtgebruikhandeling.bezwaren.bevoegd o.voorwaardenVerkrijger = false := by
  simp [OvergedragenVruchtgebruik.einde, OvergedragenVruchtgebruik.voorwaardenVerkrijger, Vruchtgebruiker.einde, Vruchtgebruikhandeling.bevoegd, h, ht]

/-- Art. 3:224: wil hij om de lasten van zijn recht af, dan moet de hoofdgerechtigde meewerken aan afstand op zijn kosten. Art. 3:225: na het einde stelt hij de goederen ter beschikking. -/
@[artikel "3:224", artikel "3:225"]
def art3_224_medewerkingVerplicht (vanwegeLasten opKostenVruchtgebruiker : Bool) : Bool := vanwegeLasten && opKostenVruchtgebruiker

/-! ## Gebruik en bewoning (art. 3:226) -/

/-- De rechten van art. 3:226 naast vruchtgebruik. -/
@[artikel "3:226" 1, artikel "3:226" 2, artikel "3:226" 3]
inductive GebruikVorm where
  | vruchtgebruik
  /-- Lid 2: gebruiken, en vruchten voor zover hij en zijn gezin die nodig hebben. -/
  | gebruik
  /-- Lid 3: de woning met zijn gezin bewonen. -/
  | bewoning
  deriving DecidableEq, Repr

/-- De vruchten die hij mag houden. `behoefte`: wat hij en zijn gezin nodig hebben. -/
@[artikel "3:226" 2, artikel "3:226" 3]
def GebruikVorm.vruchten (g : GebruikVorm) (opbrengst behoefte : Nat) : Nat := match g with
  | .vruchtgebruik => opbrengst
  | .gebruik => min opbrengst behoefte
  | .bewoning => 0

/-- Art. 3:226 lid 4: overdragen, bezwaren of aan een ander laten kan alleen bij vruchtgebruik (art. 3:223). -/
@[artikel "3:226" 1, artikel "3:226" 4]
def GebruikVorm.overTeDragenOfTeVerhuren : GebruikVorm → Bool
  | .vruchtgebruik => true
  | .gebruik | .bewoning => false

/-- **Wie een woonrecht heeft en naar een verpleeghuis gaat, mag het huis niet verhuren; een vruchtgebruiker mag dat vaak wel.** Ook bezwaren kan niet. -/
theorem art3_226_verpleeghuis : GebruikVorm.bewoning.overTeDragenOfTeVerhuren = false ∧ (Vruchtgebruikhandeling.verhuren false).bevoegd = true := by decide

end Wetgeving.BurgerlijkWetboek
