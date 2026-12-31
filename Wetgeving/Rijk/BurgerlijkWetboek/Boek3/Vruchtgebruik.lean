import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.VerkrijgendeVerjaring
import Basis.Kalender

/-!
# Burgerlijk Wetboek Boek 3, titel 8: vruchtgebruik (art. 3:201–3:226)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De vruchtgebruiker gebruikt andermans goed en houdt de vruchten; de hoofdgerechtigde blijft eigenaar. `Vruchtgebruikhandeling.bevoegd` zegt wat de vruchtgebruiker alleen mag, `Vruchtgebruikhandeling.mogen` wat zij samen of de hoofdgerechtigde alleen mogen. Wat bij de vestiging is bepaald, staat per bevoegdheid in
`Vruchtgebruikvoorwaarden`. Art. 3:204 is vervallen. Het bewind van art. 3:221 lid 3 verwijst naar Boek 4 (`Boek4/TestamentairBewind.lean`); zie `Geleendbewind` in `Samenhang/ErfrechtEnGemeenschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-- Aan welke kant van het vruchtgebruik iemand staat. -/
inductive Vruchtgebruikzijde where
  | vruchtgebruiker | hoofdgerechtigde | ander
  deriving DecidableEq, Repr

/-! ## Ontstaan en einde (art. 3:201–3:203) -/

/-- Art. 3:201: kan deze persoon het vruchtgebruik hebben? Alleen van goederen "die aan een ander toebehoren". Van een goed van meer eigenaren kan ook een van hen het krijgen: het behoort dan ook aan een ander toe. -/
@[artikel "3:201"]
def art3_201_mogelijk (eigenaren : List String) (vruchtgebruiker : String) : Bool := eigenaren.any (· != vruchtgebruiker)

/-- **Op je eigen huis kun je geen vruchtgebruik hebben, op het huis dat je met je broer bezit wel.** -/
theorem art3_201_eigenHuis : art3_201_mogelijk ["A"] "A" = false ∧ art3_201_mogelijk ["A"] "B" = true ∧ art3_201_mogelijk ["A", "B"] "A" = true ∧ art3_201_mogelijk [] "A" = false := by decide

/-- Hoe vruchtgebruik ontstaat (art. 3:202). -/
@[artikel "3:202"]
inductive OntstaanVruchtgebruik where
  /-- Door vestiging: op dezelfde manier als overdracht van het goed zelf (art. 3:98). -/
  | vestiging (o : Overdracht)
  /-- Door verjaring: `bezit` van het vruchtgebruik van `goed`. `laatste`: de laatste dag van de vordering tegen dat bezit (art. 3:105). -/
  | verjaring (goed : Goed) (bezit : List Bezitsfase) (laatste : Option Dag) (op : Dag)

/-- Art. 3:202: is er zo een vruchtgebruik ontstaan? Verjaring gaat volgens art. 3:99 (te goeder trouw) of 3:105. -/
@[artikel "3:202"]
def OntstaanVruchtgebruik.ontstaat : OntstaanVruchtgebruik → Bool
  | .vestiging o => (match o.goed with | .beperktRecht .vruchtgebruik _ => true | _ => false) && o.handeling == .vestiging && o.geldig
  | .verjaring g bezit laatste op => isVerjaard (art3_99_laatsteDag (.beperktRecht .vruchtgebruik g) bezit) op || art3_105_verkrijgt laatste bezit op

/-- **Vruchtgebruik van een huis ontstaat bij de notaris, of na tien jaar bezit te goeder trouw**; te kwader trouw pas als de eigenaar niets meer kan vorderen. Wie een bestaand vruchtgebruik overdraagt, een onderhandse akte tekent of een hypotheek vestigt, laat geen vruchtgebruik ontstaan. -/
theorem art3_202_huis : let o (r : Recht) (h : Goederenhandeling) (l : Levering) : OntstaanVruchtgebruik := .vestiging { goed := .beperktRecht r voorbeeldGrond, handeling := h, levering := l }
    let bezit (trouw : Bool) : List Bezitsfase := [{ van := Datum.nr ⟨2010, 3, 1⟩, teGoederTrouw := trouw }]; let na (trouw : Bool) (laatste : Option Dag) (op : Datum) := (OntstaanVruchtgebruik.verjaring voorbeeldGrond (bezit trouw) laatste op.nr).ontstaat
    (o .vruchtgebruik .vestiging .akteEnInschrijving).ontstaat = true ∧ (o .vruchtgebruik .vestiging .akteEnMededeling).ontstaat = false ∧ (o .vruchtgebruik .overdracht .akteEnInschrijving).ontstaat = false ∧ (o .hypotheek .vestiging .akteEnInschrijving).ontstaat = false ∧
    na true none ⟨2020, 3, 1⟩ = false ∧ na true none ⟨2020, 3, 2⟩ = true ∧ na false none ⟨2025, 1, 1⟩ = false ∧ na false (some (Datum.nr ⟨2024, 1, 1⟩)) ⟨2025, 1, 1⟩ = true := by decide +kernel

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
  eerste wet afgesproken

/-- **Een stichting houdt vruchtgebruik nooit langer dan dertig jaar**, ook niet als iets anders is afgesproken. -/
theorem art3_203_dertigJaar (o a : Option Dag) (g e : Dag) (h : (Vruchtgebruiker.rechtspersoon o).einde g a = some e) : e ≤ jarenLater g 30 := by
  cases o <;> cases a <;> simp only [Vruchtgebruiker.einde, Option.elim, eerste, Option.some.injEq] at h <;> subst h
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)

/-- **Wordt de stichting eerder ontbonden, dan eindigt het die dag**; anders precies na dertig jaar, of op de eerdere dag die is afgesproken. -/
theorem art3_203_ontbonden : let g := Datum.nr ⟨2000, 5, 1⟩; let na (o a : Option Datum) := (Vruchtgebruiker.rechtspersoon (o.map (·.nr))).einde g (a.map (·.nr))
    na none none = some (Datum.nr ⟨2030, 5, 1⟩) ∧ na (some ⟨2012, 1, 1⟩) none = some (Datum.nr ⟨2012, 1, 1⟩) ∧ na (some ⟨2035, 1, 1⟩) none = some (Datum.nr ⟨2030, 5, 1⟩) ∧ na none (some ⟨2010, 5, 1⟩) = some (Datum.nr ⟨2010, 5, 1⟩) := by decide +kernel

/-- **"Vruchtgebruik voor vijftig jaar" eindigt toch bij de dood**, en gaat niet over op de erfgenamen. Voor tien jaar gevestigd, eindigt het na tien jaar, ook als de vruchtgebruiker dan nog leeft. -/
theorem art3_203_dood (g d a : Dag) (h : d ≤ a) : (Vruchtgebruiker.mens (some d)).einde g (some a) = some d ∧ (Vruchtgebruiker.mens none).einde g (some a) = some a ∧ (Vruchtgebruiker.mens none).einde g = none := by
  simp [Vruchtgebruiker.einde, eerste, Nat.min_eq_left h]

/-- Art. 3:203 lid 1: kan het worden gevestigd? Een `Bool` per persoon: bestaat hij op het ogenblik van de vestiging? `eersten`: wie het recht meteen krijgt, een of meer gezamenlijk; `lateren`: wie bij opvolging later aan de beurt komt. "Ook de later geroepenen" moeten bestaan, dus de eersten ook. -/
@[artikel "3:203" 1]
def art3_203_vestigingMogelijk (eersten lateren : List Bool) : Bool := !eersten.isEmpty && (eersten ++ lateren).all id

/-- **Voor een kleinkind dat nog niet bestaat, kan geen vruchtgebruik worden gevestigd**, ook niet samen met iemand anders of voor later. -/
theorem art3_203_kleinkind : art3_203_vestigingMogelijk [true] [] = true ∧ art3_203_vestigingMogelijk [true, true] [] = true ∧ art3_203_vestigingMogelijk [true] [true] = true ∧ art3_203_vestigingMogelijk [true, false] [] = false ∧ art3_203_vestigingMogelijk [true] [true, false] = false ∧
    art3_203_vestigingMogelijk [] [true] = false := by decide

/-- Art. 3:203 lid 2: valt een van meer vruchtgebruikers weg, dan groeien de aandelen van de anderen naar evenredigheid, tenzij anders is bepaald. `over`: de aandelen van wie overblijven; `weg`: het vrijgekomen aandeel. Elk aandeel wordt naar beneden afgerond; volgens de wet wast het hele aandeel aan, dus neem kleine
eenheden als het op de rest aankomt. -/
@[artikel "3:203" 2]
def aanwas (andersBepaald : Bool) (over : List Nat) (weg : Nat) : List Nat := if andersBepaald then over else (over.zip (evenredig weg over)).map fun (a, b) => a + b

/-- **Van drie vruchtgebruikers met 50, 25 en 25 procent sterft de laatste: de anderen krijgen er 16 en 8 bij**, na afronding. Sluit de akte aanwas uit, dan houden zij wat zij hadden. -/
theorem art3_203_aanwas : aanwas false [50, 25] 25 = [66, 33] ∧ aanwas false [50, 50] 100 = [100, 100] ∧ aanwas true [50, 25] 25 = [50, 25] := by decide

/-- Art. 3:203 lid 2: wanneer eindigt een vruchtgebruik voor meer personen? Pas met het recht van de laatste; `none` zolang het recht van een van hen loopt. `eindes`: het einde per persoon (`Vruchtgebruiker.einde`). `andersBepaald`: een eerdere dag, zoals het eerste overlijden; later kan niet (lid 2, eerste zin). -/
@[artikel "3:203" 2]
def gezamenlijkEinde (eindes : List (Option Dag)) (andersBepaald : Option Dag := none) : Option Dag :=
  eerste (if eindes.all (·.isSome) then (eindes.filterMap id).max? else none) andersBepaald

/-- **Sterft de een, dan houdt de ander het hele vruchtgebruik; pas bij de tweede dood is het voorbij.** De akte kan een eerdere dag noemen, geen latere. -/
theorem art3_203_tweedeDood : let a := (Vruchtgebruiker.mens (some 300)).einde 0; let b := (Vruchtgebruiker.mens (some 200)).einde 0; let levend := (Vruchtgebruiker.mens none).einde 0
    gezamenlijkEinde [a, b] = some 300 ∧ gezamenlijkEinde [b, a] = some 300 ∧ gezamenlijkEinde [a, levend] = none ∧ gezamenlijkEinde [a, b] (some 200) = some 200 ∧ gezamenlijkEinde [a, b] (some 400) = some 300 ∧ gezamenlijkEinde [a, levend] (some 200) = some 200 := by decide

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

/-- Art. 3:205 lid 2: kan hij deze bijzonderheid in de beschrijving laten opnemen? Beiden hebben dat recht. `dienstig`: zij helpt om de toestand van de zaken te kennen. -/
@[artikel "3:205" 2]
def Vruchtgebruikzijde.magLatenOpnemen (z : Vruchtgebruikzijde) (dienstig : Bool) : Bool := z != .ander && dienstig

/-- **Niet alleen de eigenaar kan de krassen op de vloer laten noteren, de vruchtgebruiker ook.** Een beschrijving bij de keukentafel telt alleen met de eigenaar erbij en een afspraak over het bewaren. -/
theorem art3_205_krassen (b : Bool) : Vruchtgebruikzijde.vruchtgebruiker.magLatenOpnemen b = b ∧ Vruchtgebruikzijde.hoofdgerechtigde.magLatenOpnemen b = b ∧ Vruchtgebruikzijde.ander.magLatenOpnemen b = false ∧
    (Boedelbeschrijving.onderhands true b).voldoet = b ∧ (Boedelbeschrijving.onderhands false b).voldoet = false ∧ (Boedelbeschrijving.notarieel b).voldoet = b ∧ Boedelbeschrijving.doorBewind.voldoet = true ∧ Boedelbeschrijving.geen.voldoet = false := by cases b <;> decide

/-- Een plicht van de vruchtgebruiker tegenover de hoofdgerechtigde (art. 3:205 en 3:206). -/
@[artikel "3:205" 5, artikel "3:206" 1]
inductive Vruchtgebruikplicht where
  | beschrijving
  /-- Art. 3:205 lid 4. -/
  | jaarlijkseOpgave
  /-- Art. 3:206 lid 1. -/
  | zekerheid
  deriving DecidableEq, Repr

/-- Art. 3:205 lid 5 en 3:206 lid 1: rust de plicht nog op hem als hij ervan is vrijgesteld? Alleen van zekerheid kan dat. Voor het vruchtgebruik van art. 4:19 en 4:21 gaat het anders (art. 4:23 lid 1 onder a). -/
@[artikel "3:205" 5, artikel "3:206" 1]
def Vruchtgebruikplicht.rust (p : Vruchtgebruikplicht) (vrijgesteld : Bool) : Bool := !(vrijgesteld && p == .zekerheid)

/-- Art. 3:205 lid 3: zolang de beschrijving er niet is, mag de hoofdgerechtigde levering en afgifte opschorten. -/
@[artikel "3:205" 3, artikel "3:205" 5]
def art3_205_magOpschorten (b : Boedelbeschrijving) (vrijgesteld : Bool) : Bool := Vruchtgebruikplicht.beschrijving.rust vrijgesteld && !b.voldoet

/-- Art. 3:205 lid 4: is de jaarlijkse opgave verschuldigd? -/
@[artikel "3:205" 4, artikel "3:205" 5]
def art3_205_opgaveVerschuldigd (vorige op : Dag) (vrijgesteld : Bool) : Bool := Vruchtgebruikplicht.jaarlijkseOpgave.rust vrijgesteld && decide (jarenLater vorige 1 ≤ op)

/-- De jaarlijkse opgave (art. 3:205 lid 4). -/
@[artikel "3:205" 4]
structure Jaaropgave where
  ondertekend : Bool
  nauwkeurig : Bool
  /-- Zij noemt de goederen die er niet meer zijn. -/
  nietMeerAanwezig : Bool
  /-- Zij noemt wat daarvoor in de plaats kwam. -/
  inDePlaatsGekomen : Bool
  /-- Zij noemt de voordelen die geen vruchten zijn. -/
  voordelenGeenVruchten : Bool
  deriving DecidableEq, Repr

@[artikel "3:205" 4]
def Jaaropgave.voldoet (o : Jaaropgave) : Bool := o.ondertekend && o.nauwkeurig && o.nietMeerAanwezig && o.inDePlaatsGekomen && o.voordelenGeenVruchten

/-- **De opgave komt elk jaar, ondertekend en volledig.** Vergeet de vruchtgebruiker de verkochte kast, wat ervoor in de plaats kwam of een bonusaandeel, dan voldoet zij niet. -/
theorem art3_205_lid4_opgave : let dag (j m d : Nat) := Datum.nr ⟨j, m, d⟩; let v := dag 2025 3 1
    art3_205_opgaveVerschuldigd v (dag 2026 2 28) false = false ∧ art3_205_opgaveVerschuldigd v (dag 2026 3 1) false = true ∧ Jaaropgave.voldoet ⟨true, true, true, true, true⟩ = true ∧ Jaaropgave.voldoet ⟨false, true, true, true, true⟩ = false ∧ Jaaropgave.voldoet ⟨true, false, true, true, true⟩ = false ∧
    Jaaropgave.voldoet ⟨true, true, false, true, true⟩ = false ∧ Jaaropgave.voldoet ⟨true, true, true, false, true⟩ = false ∧ Jaaropgave.voldoet ⟨true, true, true, true, false⟩ = false := by decide +kernel

/-- Art. 3:205 lid 6: betaalt de vruchtgebruiker de kosten van beschrijving en opgave? Ja, tenzij anders is bepaald. -/
@[artikel "3:205" 6]
def art3_205_kostenVruchtgebruiker (andersBepaald : Bool) : Bool := !andersBepaald

/-- Wat de hoofdgerechtigde beschermt (art. 3:206). -/
@[artikel "3:206" 1, artikel "3:206" 2]
inductive Waarborg where
  | zekerheid
  /-- Lid 2: de hoofdgerechtigde kan elk jaar verlangen dat hem de zaken worden getoond. -/
  | jaarlijksTonen
  /-- Een bewind beveiligt de hoofdgerechtigde al. -/
  | geen
  deriving DecidableEq, Repr

@[artikel "3:206" 1, artikel "3:206" 2]
def art3_206_waarborg (vrijgesteld voldoendeBeveiligdDoorBewind : Bool) : Waarborg := if !Vruchtgebruikplicht.zekerheid.rust vrijgesteld then .jaarlijksTonen else if voldoendeBeveiligdDoorBewind then .geen else .zekerheid

/-- **Een testament kan de weduwe vrijstellen van zekerheid, maar niet van de boedelbeschrijving en de jaarlijkse opgave** (art. 3:205 lid 5 en 3:206 lid 1). In plaats van zekerheid komt het jaarlijkse tonen. De beschrijving betaalt zij, tenzij iets anders is bepaald. -/
theorem art3_205_geenVrijstelling (v : Bool) : art3_205_magOpschorten .geen v = true ∧ art3_205_magOpschorten .doorBewind v = false ∧ art3_205_opgaveVerschuldigd (Datum.nr ⟨2025, 3, 1⟩) (Datum.nr ⟨2026, 3, 1⟩) v = true ∧ art3_206_waarborg true v = .jaarlijksTonen ∧ art3_206_waarborg false false = .zekerheid ∧
    art3_206_waarborg false true = .geen ∧ art3_205_kostenVruchtgebruiker v = !v := by cases v <;> decide +kernel

/-- Art. 3:206 lid 2: heeft de vruchtgebruiker aan het verlangen om te tonen voldaan? Bij waardepapieren en gelden is een verklaring van een geregistreerde kredietinstelling genoeg, behalve bij bijzondere omstandigheden. -/
@[artikel "3:206" 2]
def art3_206_getoond (zaakGetoond waardepapierOfGeld verklaringKredietinstelling bijzondereOmstandigheden : Bool) : Bool := zaakGetoond || (waardepapierOfGeld && verklaringKredietinstelling && !bijzondereOmstandigheden)

/-- **Het spaargeld hoeft niet op tafel: een verklaring van de bank volstaat.** Voor het schilderij helpt die niet. -/
theorem art3_206_spaargeld (g v b : Bool) : art3_206_getoond false true true false = true ∧ art3_206_getoond false false v b = false ∧ art3_206_getoond false g false b = false ∧ art3_206_getoond false g v true = false ∧ art3_206_getoond true g v b = true := by cases g <;> cases v <;> cases b <;> decide

/-- Art. 3:209 lid 1: moet hij dit gevaar verzekeren? Een gebouw altijd tegen brand; verder wat gebruikelijk is. -/
@[artikel "3:209" 1]
def art3_209_verzekeren (gebouwTegenBrand gebruikelijk : Bool) : Bool := gebouwTegenBrand || gebruikelijk

/-- Art. 3:209 lid 2: welke premie moet de vruchtgebruiker vergoeden als de hoofdgerechtigde zelf dit gevaar verzekert? Alleen "voor zover" hij het zelf moest doen en dat niet deed. -/
@[artikel "3:209" 2]
def art3_209_teVergoeden (gebouwTegenBrand gebruikelijk vruchtgebruikerVerzekerde : Bool) (premie : Nat) : Nat := if art3_209_verzekeren gebouwTegenBrand gebruikelijk && !vruchtgebruikerVerzekerde then premie else 0

/-- **Verzekert de vruchtgebruiker het huis niet tegen brand, dan doet de eigenaar het op zijn kosten.** Een ongebruikelijke verzekering betaalt de eigenaar zelf, en een tweede polis ook. -/
theorem art3_209_brand (g b : Bool) (p : Nat) : art3_209_teVergoeden true g false p = p ∧ art3_209_teVergoeden false true false p = p ∧ art3_209_teVergoeden false false false p = 0 ∧ art3_209_teVergoeden b g true p = 0 := by cases g <;> cases b <;> simp [art3_209_teVergoeden, art3_209_verzekeren]

/-! ## Wie mag wat (art. 3:207–3:219) -/

/-- Wat iemand met een goed in vruchtgebruik wil doen. -/
@[artikel "3:207" 1, artikel "3:207" 2, artikel "3:208" 1, artikel "3:210" 1, artikel "3:210" 2, artikel "3:212" 1, artikel "3:212" 3, artikel "3:217" 1, artikel "3:217" 2, artikel "3:218", artikel "3:219"]
inductive Vruchtgebruikhandeling where
  /-- Art. 3:207 lid 1: gebruiken of verbruiken. `volgensRegels`: mag het volgens de regels van de vestiging; `none`: die zeggen er niets over. Alleen dan tellen de aard van de goederen en de plaatselijke gewoonten. -/
  | gebruiken (volgensRegels : Option Bool) (volgensAard volgensGewoonten : Bool)
  /-- Art. 3:207 lid 2: wat tot een goed beheer dienstig kan zijn. -/
  | beheren
  /-- Art. 3:208 lid 1: de bestemming van een zaak veranderen. -/
  | bestemmingWijzigen
  /-- Art. 3:210 lid 1: nakoming eisen van een vordering en betaling aannemen. -/
  | innen
  /-- Art. 3:210 lid 2: een overeenkomst ontbinden of opzeggen. -/
  | ontbindenOfOpzeggen (dienstigAanBeheer : Bool)
  /-- Art. 3:212: vervreemden. `bestemdVoorVervreemding`: zoals winkelvoorraad; `volgensBestemming`: zij wordt vervreemd zoals zij is bestemd, dus verkocht en niet weggegeven. -/
  | vervreemden (bestemdVoorVervreemding volgensBestemming : Bool)
  /-- Art. 3:212 lid 3: bezwaren. -/
  | bezwaren
  /-- Art. 3:217: verhuren of verpachten. `onroerendEnNietVerhuurd`: een onroerende zaak die bij de vestiging niet verhuurd of verpacht was. -/
  | verhuren (onroerendEnNietVerhuurd : Bool)
  /-- Art. 3:218: procederen over beider recht, als de ander op tijd in het geding wordt geroepen. -/
  | procederen (anderOpgeroepen : Bool)
  /-- Art. 3:219: stemmen. `erfrechtelijk`: het vruchtgebruik van art. 4:19 of 4:21. `eigenRegel`: voor aandelen en appartementsrechten beslissen art. 2:88, 2:197 en 5:123; vul dan in of de vruchtgebruiker volgens `art2_88_stemtVruchtgebruiker` of `stemrechtAppartement` stemt. -/
  | stemmen (erfrechtelijk : Bool) (eigenRegel : Option Bool := none)
  /-- Al het andere (art. 3:207 lid 2, tweede zin). -/
  | overig
  deriving DecidableEq, Repr

/-- Wat er bij de vestiging is bepaald of later is toegestaan. Elke bevoegdheid staat apart: wie mag verhuren, mag nog niet verkopen. Bij `innen`, `ontbinden`, `verhuren` en `stemmen` is `none`: er is niets bepaald, dus de wet beslist. -/
@[artikel "3:210" 1, artikel "3:210" 2, artikel "3:212" 2, artikel "3:215" 1, artikel "3:215" 2, artikel "3:217" 1, artikel "3:217" 2, artikel "3:219"]
structure Vruchtgebruikvoorwaarden where
  /-- Toestemming van de hoofdgerechtigde of machtiging van de kantonrechter voor deze handeling. -/
  toestemmingOfMachtiging : Bool := false
  /-- Art. 3:212 lid 2: hij mag bij de vestiging ook over andere goederen beschikken. -/
  magBeschikken : Bool := false
  /-- Art. 3:215 lid 1: hij mag vervreemden en verteren. -/
  magVerteren : Bool := false
  /-- Art. 3:215 lid 2: per aangewezen persoon: gaf hij toestemming? -/
  aangewezenen : List Bool := []
  /-- Art. 3:215 lid 2: werkt de bewindvoerder mee; `none`: er is geen bewind. -/
  bewindvoerder : Option Bool := none
  innen : Option Bool := none
  ontbinden : Option Bool := none
  verhuren : Option Bool := none
  stemmen : Option Bool := none
  deriving DecidableEq, Repr

/-- Heeft hij een ruimere bevoegdheid dan de wet geeft? Art. 3:212 lid 2: dan gelden art. 3:208, 3:210 lid 2 en 3:217 lid 2, lid 3, tweede zin, en lid 4 niet. Leeskeuze: wie mag vervreemden en verteren (art. 3:215), heeft ook de bevoegdheid van art. 3:212 lid 2. Andere lezing: art. 3:215 staat op zichzelf en zet die regels niet opzij. -/
@[artikel "3:212" 2, artikel "3:215" 1]
def Vruchtgebruikvoorwaarden.verruimd (v : Vruchtgebruikvoorwaarden) : Bool := v.magBeschikken || v.magVerteren

/-- Art. 3:215 lid 2, eerste zin: stemmen alle personen toe die "bij verlening van de bevoegdheid" zijn aangewezen? Dat telt alleen als hij op die verleende bevoegdheid steunt. -/
@[artikel "3:215" 2]
def Vruchtgebruikvoorwaarden.aangewezenenStemmenToe (v : Vruchtgebruikvoorwaarden) : Bool := v.aangewezenen.all id

/-- Art. 3:215 lid 2, tweede zin: werkt de bewindvoerder mee, als er bewind is? Zonder hem kan het niet, waar de bevoegdheid ook op steunt. -/
@[artikel "3:215" 2]
def Vruchtgebruikvoorwaarden.bewindvoerderWerktMee (v : Vruchtgebruikvoorwaarden) : Bool := v.bewindvoerder.getD true

/-- Art. 3:215 lid 2: laat het bewind deze handeling toe? Vervreemden kan alleen met de bewindvoerder, ook met toestemming van de hoofdgerechtigde en ook bij verkoopwaar. Leeskeuze: bezwaren telt daarbij als vervreemden. Andere lezing: het lid noemt alleen vervreemding en vertering. Voor beheren, innen, verhuren en de rest regelen art. 4:166 en
4:167 wat onder bewind kan (`Rechthebbendehandeling.wijze`); die beperking zit niet in deze regel. -/
@[artikel "3:215" 2]
def Vruchtgebruikhandeling.bewindLaatToe (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden) : Bool := match h with
  | .vervreemden _ _ | .bezwaren => v.bewindvoerderWerktMee
  | _ => true

/-- Mag de vruchtgebruiker het alleen? Het beheer van art. 3:207 lid 2 kan niet worden uitgesloten, omdat die zin geen "tenzij" kent. Steunt een vervreemding op de verleende bevoegdheid, dan moeten de aangewezen personen toestemmen (art. 3:215 lid 2); bij toestemming van de hoofdgerechtigde of voor verkoopwaar niet. Een bewindvoerder moet aan elke
vervreemding of bezwaring meewerken (`bewindLaatToe`); wat het bewind verder beperkt (art. 4:166 en 4:167), staat hier niet. Leeskeuze: de aangewezenen tellen ook bij bezwaren, en bij wie alleen mag beschikken. Andere lezing: art. 3:215 lid 2 noemt alleen vervreemding en vertering, en alleen bij wie beide mag. -/
@[artikel "3:207" 1, artikel "3:207" 2, artikel "3:208" 1, artikel "3:210" 1, artikel "3:210" 2, artikel "3:212" 1, artikel "3:212" 2, artikel "3:212" 3, artikel "3:215" 2, artikel "3:217" 1, artikel "3:217" 2, artikel "3:218", artikel "3:219"]
def Vruchtgebruikhandeling.bevoegd (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden := {}) : Bool := h.bewindLaatToe v && match h with
  | .gebruiken regels aard gewoonten => regels.getD (aard && gewoonten)
  | .beheren => true
  | .bestemmingWijzigen => v.toestemmingOfMachtiging || v.verruimd
  | .innen => v.innen.getD true
  | .ontbindenOfOpzeggen b => v.ontbinden.getD (b || v.verruimd)
  | .vervreemden bestemd volgens => (bestemd && volgens) || v.toestemmingOfMachtiging || (v.verruimd && v.aangewezenenStemmenToe)
  | .bezwaren => v.toestemmingOfMachtiging || (v.verruimd && v.aangewezenenStemmenToe)
  | .verhuren b => v.verhuren.getD (!b || v.toestemmingOfMachtiging || v.verruimd)
  | .procederen b => b
  | .stemmen erfrechtelijk eigenRegel => eigenRegel.getD (v.stemmen.getD erfrechtelijk)
  | .overig => false

/-- **De weduwe met vruchtgebruik van het huis mag het niet verkopen en ook niet voor het eerst verhuren, maar wel de winkelvoorraad verkopen.** Weggeven mag zij die voorraad niet. Was het huis al verhuurd, dan mag zij het blijven verhuren, tenzij dat is uitgesloten. -/
theorem art3_212_weduwe : (Vruchtgebruikhandeling.vervreemden false true).bevoegd = false ∧ (Vruchtgebruikhandeling.verhuren true).bevoegd = false ∧ (Vruchtgebruikhandeling.vervreemden true true).bevoegd = true ∧ (Vruchtgebruikhandeling.vervreemden true false).bevoegd = false ∧
    (Vruchtgebruikhandeling.verhuren false).bevoegd = true ∧ (Vruchtgebruikhandeling.verhuren false).bevoegd { verhuren := some false } = false := by decide

/-- **Wie volgens de akte het huis mag verhuren, mag het nog niet verkopen, bezwaren of verbouwen, en stemt niet.** Ook de andere bepalingen geven alleen wat zij noemen. -/
theorem art3_212_apart : let huis := Vruchtgebruikhandeling.vervreemden false false; let alles : List Vruchtgebruikhandeling := [huis, .bezwaren, .bestemmingWijzigen, .ontbindenOfOpzeggen false, .verhuren true, .stemmen false]; let mag (v : Vruchtgebruikvoorwaarden) := alles.map (·.bevoegd v)
    mag {} = [false, false, false, false, false, false] ∧ mag { verhuren := some true } = [false, false, false, false, true, false] ∧ mag { ontbinden := some true } = [false, false, false, true, false, false] ∧ mag { stemmen := some true } = [false, false, false, false, false, true] ∧
    mag { magBeschikken := true } = [true, true, true, true, true, false] ∧ mag { magVerteren := true } = [true, true, true, true, true, false] ∧ mag { toestemmingOfMachtiging := true } = [true, true, true, false, true, false] := by decide

/-- **Het huis verkopen kan ook wie dat mag, niet zonder de bewindvoerder en iedereen die daarvoor is aangewezen.** Geeft de hoofdgerechtigde zelf toestemming, dan zijn de aangewezen personen niet nodig, maar de bewindvoerder wel. Ook winkelvoorraad kan niet zonder hem worden verkocht. -/
theorem art3_215_lid2_verkoop : let mag (v : Vruchtgebruikvoorwaarden) := ((Vruchtgebruikhandeling.vervreemden false false).bevoegd v, Vruchtgebruikhandeling.bezwaren.bevoegd v); let v : Vruchtgebruikvoorwaarden := { magVerteren := true }
    mag { v with bewindvoerder := some false } = (false, false) ∧ mag { v with bewindvoerder := some true } = (true, true) ∧ mag { v with aangewezenen := [true, false] } = (false, false) ∧ mag { v with aangewezenen := [true, true] } = (true, true) ∧ mag { v with aangewezenen := [true], bewindvoerder := some false } = (false, false) ∧
    mag { v with aangewezenen := [false], bewindvoerder := some true } = (false, false) ∧ mag { v with bewindvoerder := some false, toestemmingOfMachtiging := true } = (false, false) ∧ mag { bewindvoerder := some true, toestemmingOfMachtiging := true } = (true, true) ∧ mag { v with aangewezenen := [false], toestemmingOfMachtiging := true } = (true, true) ∧
    (let voorraad := Vruchtgebruikhandeling.vervreemden true true; voorraad.bevoegd { bewindvoerder := some false } = false ∧ voorraad.bevoegd { bewindvoerder := some true } = true ∧ voorraad.bevoegd { aangewezenen := [false] } = true) := by decide

/-- **De regels van de akte gaan voor op de gewoonte**: wat zij verbiedt mag niet, hoe gebruikelijk het ook is. Zegt zij niets, dan tellen aard en gewoonte allebei. Een vordering innen mag hij, tenzij de akte dat uitsluit; een overeenkomst opzeggen alleen voor goed beheer. -/
theorem art3_207_volgorde (a g : Bool) : (Vruchtgebruikhandeling.gebruiken (some false) a g).bevoegd = false ∧ (Vruchtgebruikhandeling.gebruiken (some true) a g).bevoegd = true ∧ (Vruchtgebruikhandeling.gebruiken none a g).bevoegd = (a && g) ∧ Vruchtgebruikhandeling.beheren.bevoegd = true ∧
    Vruchtgebruikhandeling.innen.bevoegd { innen := some false } = false ∧ (Vruchtgebruikhandeling.ontbindenOfOpzeggen a).bevoegd = a ∧ (Vruchtgebruikhandeling.ontbindenOfOpzeggen a).bevoegd { ontbinden := some false } = false := by cases a <;> cases g <;> decide

/-- Art. 3:219: wie stemt? Buiten de eigen regels van Boek 2 en 5 de hoofdgerechtigde, tenzij bij de vestiging anders is bepaald; bij het vruchtgebruik van art. 4:19 en 4:21 de vruchtgebruiker, tenzij anders is bepaald. Leeskeuze: "eveneens" betekent "ook dan", dus de vruchtgebruiker stemt in plaats van de hoofdgerechtigde, want één stem
kan niet twee keer worden uitgebracht. Andere lezing: beiden hebben het stemrecht. -/
@[artikel "3:219"]
def art3_219_stemgerechtigde (erfrechtelijk : Bool) (eigenRegel bijVestiging : Option Bool) : Vruchtgebruikzijde :=
  if (Vruchtgebruikhandeling.stemmen erfrechtelijk eigenRegel).bevoegd { stemmen := bijVestiging } then .vruchtgebruiker else .hoofdgerechtigde

/-- **Bij het erfrechtelijke vruchtgebruik stemt de langstlevende, bij ander vruchtgebruik de hoofdgerechtigde.** De akte kan beide omdraaien. Heeft het goed een eigen regel, zoals een appartement, dan beslist die. -/
theorem art3_219_langstlevende (e b : Bool) (a : Option Bool) : art3_219_stemgerechtigde true none none = .vruchtgebruiker ∧ art3_219_stemgerechtigde false none none = .hoofdgerechtigde ∧ art3_219_stemgerechtigde true none (some false) = .hoofdgerechtigde ∧ art3_219_stemgerechtigde false none (some true) = .vruchtgebruiker ∧
    art3_219_stemgerechtigde e (some b) a = if b then .vruchtgebruiker else .hoofdgerechtigde := by refine ⟨rfl, rfl, rfl, rfl, ?_⟩; cases b <;> rfl

/-- Art. 3:210 lid 3: de hoofdgerechtigde kan alleen innen, ontbinden of opzeggen met toestemming van de vruchtgebruiker of machtiging van de kantonrechter. -/
@[artikel "3:210" 3]
def art3_210_hoofdgerechtigdeBevoegd (toestemmingVruchtgebruiker machtiging : Bool) : Bool := toestemmingVruchtgebruiker || machtiging

/-- Mag de hoofdgerechtigde het alleen? Innen en ontbinden met toestemming of machtiging (art. 3:210 lid 3), procederen over beider recht als hij de vruchtgebruiker laat oproepen (art. 3:218), en stemmen als de vruchtgebruiker dat niet doet (art. 3:219). `v` is wat bij de vestiging is bepaald. -/
@[artikel "3:207" 2, artikel "3:210" 3, artikel "3:218", artikel "3:219"]
def Vruchtgebruikhandeling.hoofdgerechtigdeAlleen (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden) (toestemmingVruchtgebruiker machtiging : Bool) : Bool := match h with
  | .innen | .ontbindenOfOpzeggen _ => art3_210_hoofdgerechtigdeBevoegd toestemmingVruchtgebruiker machtiging
  | .procederen opgeroepen => opgeroepen
  | .stemmen e r => art3_219_stemgerechtigde e r v.stemmen == .hoofdgerechtigde
  | _ => false

/-- Art. 3:207 lid 2, tweede zin: mogen deze mensen het samen? Wat de vruchtgebruiker of de hoofdgerechtigde niet alleen mag, mogen zij "slechts tezamen". Staat het vruchtgebruik onder bewind, dan kunnen zij ook samen niet zonder de bewindvoerder vervreemden (art. 3:215 lid 2). -/
@[artikel "3:207" 2, artikel "3:210" 3, artikel "3:218"]
def Vruchtgebruikhandeling.mogen (h : Vruchtgebruikhandeling) (wie : List Vruchtgebruikzijde) (v : Vruchtgebruikvoorwaarden := {}) (toestemmingVruchtgebruiker machtiging : Bool := false) : Bool :=
  let vruchtgebruiker := wie.contains .vruchtgebruiker
  let hoofdgerechtigde := wie.contains .hoofdgerechtigde
  (vruchtgebruiker && hoofdgerechtigde && h.bewindLaatToe v) || (vruchtgebruiker && h.bevoegd v) || (hoofdgerechtigde && h.hoofdgerechtigdeAlleen v toestemmingVruchtgebruiker machtiging)

/-- **Zonder bewind kunnen vruchtgebruiker en eigenaar samen alles, alleen kan geen van beiden het huis slopen.** Een buitenstaander kan niets. -/
theorem art3_207_samen (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden) (hb : v.bewindvoerder = none) : h.mogen [.vruchtgebruiker, .hoofdgerechtigde] v = true ∧ h.mogen [.hoofdgerechtigde, .vruchtgebruiker] v = true ∧ h.mogen [.ander] v = false ∧ Vruchtgebruikhandeling.overig.mogen [.vruchtgebruiker] v = false ∧
    Vruchtgebruikhandeling.overig.mogen [.hoofdgerechtigde] v = false ∧ Vruchtgebruikhandeling.beheren.mogen [.vruchtgebruiker] v = true ∧ Vruchtgebruikhandeling.beheren.mogen [.hoofdgerechtigde] v = false := by
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩ <;> cases h <;> simp [Vruchtgebruikhandeling.mogen, Vruchtgebruikhandeling.bewindLaatToe, Vruchtgebruikvoorwaarden.bewindvoerderWerktMee, hb]

/-- **Staat het vruchtgebruik onder bewind, dan kunnen vruchtgebruiker en eigenaar het huis ook samen niet buiten de bewindvoerder om verkopen of bezwaren** (art. 3:215 lid 2). Andere dingen houdt dit lid niet tegen. -/
theorem art3_215_lid2_samen : let samen (h : Vruchtgebruikhandeling) (b : Bool) := h.mogen [.vruchtgebruiker, .hoofdgerechtigde] { bewindvoerder := some b }
    [samen (.vervreemden false false) false, samen .bezwaren false, samen (.vervreemden false false) true, samen .bezwaren true, samen .overig false] = [false, false, true, true, true] := by decide

/-- **De schuldenaar van een vordering in vruchtgebruik moet aan de vruchtgebruiker betalen, niet aan de schuldeiser zelf**, tenzij die toestemming of een machtiging heeft. Voor opzeggen geldt hetzelfde. Sluit de akte het innen door de vruchtgebruiker uit, dan mag geen van beiden het zonder meer alleen. Leeskeuze: ook dan is de schuldeiser "slechts bevoegd" met toestemming of machtiging (lid 3). Andere lezing: wat de vruchtgebruiker
niet krijgt, blijft bij de schuldeiser. -/
theorem art3_210_innen (t m b : Bool) : let innen (z : Vruchtgebruikzijde) (v : Vruchtgebruikvoorwaarden) (t m : Bool) := Vruchtgebruikhandeling.innen.mogen [z] v t m
    innen .vruchtgebruiker {} false false = true ∧ innen .vruchtgebruiker { innen := some false } false false = false ∧ innen .hoofdgerechtigde {} t m = (t || m) ∧ innen .hoofdgerechtigde { innen := some false } t m = (t || m) ∧ (Vruchtgebruikhandeling.ontbindenOfOpzeggen b).mogen [.hoofdgerechtigde] {} t m = (t || m) ∧ Vruchtgebruikhandeling.innen.mogen [.hoofdgerechtigde] = false := by
  cases t <;> cases m <;> cases b <;> decide

/-- **Ieder van beiden kan over beider recht procederen, maar niet achter de rug van de ander om** (art. 3:218). Stemmen doet er een van de twee (art. 3:219). -/
theorem art3_218_iederVanHen (b e : Bool) : (Vruchtgebruikhandeling.procederen b).mogen [.vruchtgebruiker] = b ∧ (Vruchtgebruikhandeling.procederen b).mogen [.hoofdgerechtigde] = b ∧ (Vruchtgebruikhandeling.stemmen e).mogen [.vruchtgebruiker] = e ∧ (Vruchtgebruikhandeling.stemmen e).mogen [.hoofdgerechtigde] = !e := by
  cases b <;> cases e <;> decide

/-- Art. 3:207 lid 3: handelt de vruchtgebruiker tegenover de hoofdgerechtigde zoals hij moet? Hij moet het mogen, en daarbij de zorg van een goed vruchtgebruiker in acht nemen. -/
@[artikel "3:207" 3]
def Vruchtgebruikhandeling.behoorlijk (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden) (zorgVanGoedVruchtgebruiker : Bool) : Bool := h.bevoegd v && zorgVanGoedVruchtgebruiker

/-- **Verhuren mag, maar niet aan de eerste de beste**: ook bij wat hij alleen mag, kan de vruchtgebruiker zijn zorgplicht schenden. En goede zorg maakt een verboden verkoop niet goed. -/
theorem art3_207_zorg : (Vruchtgebruikhandeling.verhuren false).bevoegd = true ∧ (Vruchtgebruikhandeling.verhuren false).behoorlijk {} false = false ∧ (Vruchtgebruikhandeling.verhuren false).behoorlijk {} true = true ∧ (Vruchtgebruikhandeling.vervreemden false false).behoorlijk {} true = false := by decide

/-- Art. 3:208 lid 2: aangebrachte veranderingen weghalen mag, tijdens en na het vruchtgebruik, als de oude toestand terugkomt en de akte niets anders bepaalt. -/
@[artikel "3:208" 2]
def art3_208_wegnemen (akteAnders oudeToestandHersteld : Bool) : Bool := !akteAnders && oudeToestandHersteld

/-- **De vruchtgebruiker mag zijn keuken meenemen als hij de oude terugzet**, tenzij de akte het verbiedt. -/
theorem art3_208_keuken (b : Bool) : art3_208_wegnemen false true = true ∧ art3_208_wegnemen false false = false ∧ art3_208_wegnemen true b = false := by cases b <;> decide

/-- Art. 3:211 lid 1: houdt de hoofdgerechtigde zijn recht op dit goed? `onderVruchtgebruik`: het hoort bij de goederen in vruchtgebruik. Dat het in de beschrijving of een opgave "slechts naar hun soort" is aangeduid, verandert dat niet. -/
@[artikel "3:211" 1]
def art3_211_behoudtRecht (onderVruchtgebruik _slechtsNaarSoort : Bool) : Bool := onderVruchtgebruik

/-- Art. 3:211 lid 2: moet de vruchtgebruiker het gescheiden houden van zijn overige vermogen? -/
@[artikel "3:211" 2]
def art3_211_gescheidenHouden (onderVruchtgebruik slechtsNaarSoort : Bool) : Bool := onderVruchtgebruik && slechtsNaarSoort

/-- **"Vijftig flessen wijn" in de beschrijving blijven van de eigenaar, en de vruchtgebruiker legt ze apart van zijn eigen flessen.** -/
theorem art3_211_wijn (n : Bool) : art3_211_behoudtRecht true n = true ∧ art3_211_behoudtRecht false n = false ∧ art3_211_gescheidenHouden true n = n ∧ art3_211_gescheidenHouden false n = false := by cases n <;> decide

/-- Art. 3:212 lid 3: de kantonrechter machtigt alleen als het een van beiden dient en de ander niet schaadt. -/
@[artikel "3:212" 3]
def art3_212_machtiging (dientVruchtgebruikerOfHoofdgerechtigde schaadtAnder : Bool) : Bool := dientVruchtgebruikerOfHoofdgerechtigde && !schaadtAnder

/-- **De kantonrechter staat de verkoop niet toe als niemand er beter van wordt of de ander erdoor wordt geschaad.** -/
theorem art3_212_kantonrechter (b : Bool) : art3_212_machtiging true false = true ∧ art3_212_machtiging true true = false ∧ art3_212_machtiging false b = false := by cases b <;> decide

/-! ## Wat er binnenkomt en wat terug moet (art. 3:213–3:216) -/

/-- Wat het goed oplevert of wat ervoor in de plaats komt (art. 3:213 en 3:216). -/
@[artikel "3:213" 1, artikel "3:213" 2, artikel "3:216"]
inductive Ontvangst where
  /-- Art. 3:216: een vrucht, met de dag waarop zij is afgescheiden en die waarop zij opeisbaar werd. -/
  | vrucht (soort : Vruchtsoort) (afgescheidenOp opeisbaarOp : Option Dag)
  /-- Art. 3:213 lid 1, eerste zin: wat in de plaats komt van een goed waarover is beschikt, zoals de koopprijs. `bevoegd`: er is "bevoegdelijk" beschikt. -/
  | beschikking (bevoegd : Bool)
  /-- Art. 3:213 lid 1, tweede zin: wat op een vordering is geïnd. -/
  | inning
  /-- Art. 3:213 lid 1, tweede zin: een vordering tot vergoeding, ook wegens waardevermindering. -/
  | vergoeding
  /-- Art. 3:213 lid 2: een voordeel op die dag dat geen vrucht is, zoals een bonusaandeel. -/
  | voordeelGeenVrucht (op : Dag)
  deriving DecidableEq, Repr

/-- Van wie een ontvangst is (art. 3:213 en 3:216). -/
@[artikel "3:213" 1, artikel "3:213" 2, artikel "3:216"]
inductive Ontvangstbestemming where
  | vruchtgebruiker
  /-- Van de hoofdgerechtigde, en "eveneens aan het vruchtgebruik onderworpen". -/
  | hoofdgerechtigdeBelast
  /-- Art. 3:213 en 3:216 zeggen er niets over. -/
  | nietGeregeld
  deriving DecidableEq, Repr

/-- Art. 3:213 en 3:216: van wie is het? `gevestigd` en `einde`: van wanneer tot wanneer het vruchtgebruik loopt (`Vruchtgebruiker.einde`); de laatste dag telt nog mee. -/
@[artikel "3:213" 1, artikel "3:213" 2, artikel "3:216"]
def Ontvangst.toekomt (o : Ontvangst) (gevestigd : Dag) (einde : Option Dag := none) : Ontvangstbestemming :=
  let tijdens (d : Dag) := decide (gevestigd ≤ d) && einde.all (d ≤ ·)
  match o with
  | .vrucht s a p => if s.zelfstandig (a.any tijdens) (p.any tijdens) then .vruchtgebruiker else .nietGeregeld
  | .beschikking bevoegd => if bevoegd then .hoofdgerechtigdeBelast else .nietGeregeld
  | .inning | .vergoeding => .hoofdgerechtigdeBelast
  | .voordeelGeenVrucht d => if tijdens d then .hoofdgerechtigdeBelast else .nietGeregeld

/-- **De huur is voor de vruchtgebruiker, de verkoopprijs niet**: die wordt van de hoofdgerechtigde, en de vruchtgebruiker houdt er het vruchtgebruik van. Zo gaat het ook met een geïnde vordering, een schadevergoeding en een bonusaandeel. Wie het schilderij onbevoegd verkoopt, kan zich voor de prijs niet op art. 3:213 beroepen. -/
theorem art3_213_huurEnPrijs (d : Dag) : (Ontvangst.vrucht .burgerlijk none (some d)).toekomt d = .vruchtgebruiker ∧ (Ontvangst.beschikking true).toekomt d = .hoofdgerechtigdeBelast ∧ (Ontvangst.beschikking false).toekomt d = .nietGeregeld ∧ Ontvangst.inning.toekomt d = .hoofdgerechtigdeBelast ∧
    Ontvangst.vergoeding.toekomt d = .hoofdgerechtigdeBelast ∧ (Ontvangst.voordeelGeenVrucht d).toekomt d = .hoofdgerechtigdeBelast := by simp [Ontvangst.toekomt, Vruchtsoort.zelfstandig]

/-- **De huur die een dag na de dood van de vruchtgebruiker opeisbaar wordt, is niet meer voor zijn erfgenamen**, en die van voor de vestiging was ook niet voor hem. Appels tellen als zij zijn geplukt, huur als zij opeisbaar is. -/
theorem art3_216_naHetEinde : let huur (d : Dag) := (Ontvangst.vrucht .burgerlijk none (some d)).toekomt 100 (some 200); let appels (d : Dag) := (Ontvangst.vrucht .natuurlijk (some d) none).toekomt 100 (some 200); let bonus (d : Dag) := (Ontvangst.voordeelGeenVrucht d).toekomt 100 (some 200)
    [99, 100, 200, 201].map huur = [.nietGeregeld, .vruchtgebruiker, .vruchtgebruiker, .nietGeregeld] ∧ [99, 100, 200, 201].map appels = [.nietGeregeld, .vruchtgebruiker, .vruchtgebruiker, .nietGeregeld] ∧ [99, 100, 200, 201].map bonus = [.nietGeregeld, .hoofdgerechtigdeBelast, .hoofdgerechtigdeBelast, .nietGeregeld] ∧
    (Ontvangst.vrucht .natuurlijk none (some 150)).toekomt 100 = .nietGeregeld ∧ (Ontvangst.vrucht .burgerlijk (some 150) none).toekomt 100 = .nietGeregeld := by decide

/-- Art. 3:216, tweede zin: wat het goed op dag `op` oplevert. `vruchtVolgensWet`: het is een vrucht volgens art. 3:9 (`art3_9_vrucht`); `bijVestiging`: wat daarover bij de vestiging is bepaald, dat gaat voor. -/
@[artikel "3:216"]
def art3_216_opbrengst (vruchtVolgensWet : Bool) (bijVestiging : Option Bool) (soort : Vruchtsoort) (op : Dag) : Ontvangst := if bijVestiging.getD vruchtVolgensWet then .vrucht soort (some op) (some op) else .voordeelGeenVrucht op

/-- **De akte kan een bonusaandeel tot vrucht maken, en het hout uit het bos juist niet.** -/
theorem art3_216_akte (d : Dag) (w : Bool) : (art3_216_opbrengst w (some true) .burgerlijk d).toekomt d = .vruchtgebruiker ∧ (art3_216_opbrengst w (some false) .natuurlijk d).toekomt d = .hoofdgerechtigdeBelast ∧ (art3_216_opbrengst true none .natuurlijk d).toekomt d = .vruchtgebruiker ∧
    (art3_216_opbrengst false none .burgerlijk d).toekomt d = .hoofdgerechtigdeBelast := by simp [art3_216_opbrengst, Ontvangst.toekomt, Vruchtsoort.zelfstandig]

/-- Art. 3:214 lid 1: is met het geld gedaan wat moet? In overleg met de hoofdgerechtigde vruchtdragend beleggen, of besteden in het belang van de andere goederen. `akte`: voldoet het aan wat bij de vestiging anders is bepaald; `none`: er is niets bepaald. Leeskeuze: "in overleg" geldt ook voor het besteden. -/
@[artikel "3:214" 1]
def art3_214_nagekomen (akte : Option Bool) (inOverleg vruchtdragendBelegd besteedVoorOverige : Bool) : Bool := akte.getD (inOverleg && (vruchtdragendBelegd || besteedVoorOverige))

/-- **Geld in een oude sok voldoet niet, en beleggen zonder overleg ook niet.** Een nieuw dak voor het huis in vruchtgebruik mag er wel van worden betaald. -/
theorem art3_214_sok (a b c d : Bool) : art3_214_nagekomen none true false false = false ∧ art3_214_nagekomen none false b c = false ∧ art3_214_nagekomen none true true false = true ∧ art3_214_nagekomen none true false true = true ∧ art3_214_nagekomen (some a) b c d = a := by
  cases b <;> cases c <;> cases d <;> simp [art3_214_nagekomen]

/-- Wie bij een geschil over het geld beslist (art. 3:214 lid 2). -/
@[artikel "3:214" 2]
inductive Geldbeslisser where
  /-- Bij de vestiging aangewezen. -/
  | aangewezene (naam : String)
  | kantonrechter
  deriving DecidableEq, Repr

@[artikel "3:214" 2]
def art3_214_beslisser (aangewezen : Option String) : Geldbeslisser := aangewezen.elim .kantonrechter .aangewezene

/-- Een beslissing over het vruchtgebruik. -/
@[artikel "3:210" 3, artikel "3:214" 2]
inductive Vruchtgebruikbeslissing where
  /-- Art. 3:210 lid 3: de kantonrechter laat de hoofdgerechtigde innen, ontbinden of opzeggen. -/
  | machtigingHoofdgerechtigde
  /-- Art. 3:214 lid 2: over het geld. -/
  | geld (door : Geldbeslisser)
  /-- Een machtiging voor de vruchtgebruiker (art. 3:208 lid 1, 3:212 lid 3 en 3:217 lid 2). -/
  | machtigingVruchtgebruiker
  deriving DecidableEq, Repr

/-- Art. 3:210 lid 3 en 3:214 lid 2: sluit titel 8 een hogere voorziening uit? Bij het geld alleen tegen een beschikking van de kantonrechter; over de beslissing van een aangewezen persoon zegt het lid dat niet. -/
@[artikel "3:210" 3, artikel "3:214" 2]
def Vruchtgebruikbeslissing.geenHogereVoorziening : Vruchtgebruikbeslissing → Bool
  | .machtigingHoofdgerechtigde => true
  | .geld door => door == .kantonrechter
  | .machtigingVruchtgebruiker => false

/-- **Over het geld beslist wie de akte aanwijst, en anders de kantonrechter, zonder hoger beroep.** Tegen een machtiging om het huis te verkopen sluit deze titel hoger beroep niet uit. -/
theorem art3_214_beroep (n : String) : art3_214_beslisser none = .kantonrechter ∧ art3_214_beslisser (some n) = .aangewezene n ∧ (Vruchtgebruikbeslissing.geld (art3_214_beslisser none)).geenHogereVoorziening = true ∧ (Vruchtgebruikbeslissing.geld (art3_214_beslisser (some n))).geenHogereVoorziening = false ∧
    Vruchtgebruikbeslissing.machtigingHoofdgerechtigde.geenHogereVoorziening = true ∧ Vruchtgebruikbeslissing.machtigingVruchtgebruiker.geenHogereVoorziening = false := ⟨rfl, rfl, rfl, by simp [Vruchtgebruikbeslissing.geenHogereVoorziening, art3_214_beslisser], rfl, rfl⟩

/-- Art. 3:215 lid 1: welke waarde de hoofdgerechtigde bij het einde kan opvragen. Wat de vruchtgebruiker of zijn rechtverkrijgenden niet als verteerd of door toeval verloren bewijzen, moet terug. De bevoegdheid kan geheel of gedeeltelijk zijn: `bewezenVerteerd` is wat hij binnen zijn bevoegdheid verteerde.
Zonder die bevoegdheid geldt dit lid niet; dan geeft de regel wat er had moeten zijn, zonder wat door toeval verloren ging. -/
@[artikel "3:215" 1]
def art3_215_terugTeGeven (magVerteren : Bool) (gegeven bewezenVerteerd bewezenToevalVerloren : Nat) : Nat := gegeven - ((if magVerteren then bewezenVerteerd else 0) + bewezenToevalVerloren)

/-- **Geen bonnetjes, dan alles terug.** Met bonnetjes voor € 30 en € 20 schade door toeval moet van € 100 nog € 50 terug; wie niets mocht opmaken, komt met zijn bonnetjes niet verder. -/
theorem art3_215_geenBewijs (g v : Nat) (b : Bool) : art3_215_terugTeGeven b g 0 0 = g ∧ art3_215_terugTeGeven false g v 0 = g ∧ art3_215_terugTeGeven true 100 30 20 = 50 ∧ art3_215_terugTeGeven false 100 30 20 = 80 := by cases b <;> simp [art3_215_terugTeGeven]

/-- Wat hij met de goederen zelf wil doen (art. 3:215 lid 2 en 3). -/
@[artikel "3:215" 2, artikel "3:215" 3]
inductive Vertering where
  | verteren
  /-- `gebruikelijkKlein`: een gebruikelijk klein geschenk. -/
  | schenken (gebruikelijkKlein : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:215 lid 2 en 3: mag de vruchtgebruiker verteren of weggeven? Alleen met de bevoegdheid om te vervreemden en te verteren, en met ieders medewerking. Leeskeuze: die is ook voor een klein geschenk nodig, omdat schenken vervreemden is. Andere lezing: lid 3 staat het zonder die medewerking toe. -/
@[artikel "3:215" 2, artikel "3:215" 3]
def Vertering.mag (w : Vertering) (v : Vruchtgebruikvoorwaarden) : Bool := v.magVerteren && v.aangewezenenStemmenToe && v.bewindvoerderWerktMee && match w with
  | .verteren => true
  | .schenken klein => klein

/-- **Wie het spaargeld mag opmaken, mag er ook een verjaardagscadeau van kopen, maar geen auto weggeven.** Alleen mogen beschikken is niet genoeg, en de bewindvoerder en de aangewezen personen moeten meewerken. -/
theorem art3_215_cadeau (w : Vertering) (b : Bool) : let v : Vruchtgebruikvoorwaarden := { magVerteren := true }
    Vertering.verteren.mag v = true ∧ (Vertering.schenken b).mag v = b ∧ w.mag { magBeschikken := true } = false ∧ w.mag { v with bewindvoerder := some false } = false ∧ w.mag { v with aangewezenen := [b, false] } = false := by
  cases w <;> cases b <;> simp [Vertering.mag, Vruchtgebruikvoorwaarden.aangewezenenStemmenToe, Vruchtgebruikvoorwaarden.bewindvoerderWerktMee]

/-! ## Huur na het einde (art. 3:217 lid 3–5) -/

/-- De afgesproken tijd van een huur of pacht: `tot` is de eerste dag waarop zij niet meer loopt. -/
@[artikel "3:217" 3]
structure Huurtijd where
  van : Dag
  tot : Dag
  deriving DecidableEq, Repr

@[artikel "3:217" 3]
def Huurtijd.langerDan (t : Huurtijd) (jaren : Nat) : Bool := decide (jarenLater t.van jaren < t.tot)

/-- Een huur of pacht die de vruchtgebruiker sloot (art. 3:217 lid 3). -/
@[artikel "3:217" 3]
inductive Huursoort where
  /-- Een gewone huur; `langerDanGebruik`: langer dan het plaatselijk gebruik. -/
  | gewoon (langerDanGebruik : Bool)
  /-- Bedrijfsruimte: hoogstens vijf jaar. -/
  | bedrijfsruimte (tijd : Huurtijd)
  /-- Een hoeve: hoogstens twaalf jaar. -/
  | hoeve (tijd : Huurtijd)
  /-- Los land: hoogstens zes jaar. -/
  | losLand (tijd : Huurtijd)
  deriving DecidableEq, Repr

/-- Art. 3:217 lid 3: is de huur te lang? Leeskeuze: voor bedrijfsruimte geldt alleen de grens van vijf jaar, die in de plaats komt van het plaatselijk gebruik. Andere lezing: ook een kortere huur van een winkel is te lang als zij langer is dan daar gebruikelijk. -/
@[artikel "3:217" 3]
def Huursoort.teLang : Huursoort → Bool
  | .gewoon b => b
  | .bedrijfsruimte t => t.langerDan 5
  | .hoeve t => t.langerDan 12
  | .losLand t => t.langerDan 6

/-- **Een winkel voor vijf jaar en een dag is te lang verhuurd, voor precies vijf jaar niet.** Voor een hoeve is de grens twaalf jaar, voor los land zes. -/
theorem art3_217_grenzen : let t (j d : Nat) : Huurtijd := { van := Datum.nr ⟨2020, 1, 1⟩, tot := Datum.nr ⟨j, 1, d⟩ }
    (Huursoort.bedrijfsruimte (t 2025 1)).teLang = false ∧ (Huursoort.bedrijfsruimte (t 2025 2)).teLang = true ∧ (Huursoort.hoeve (t 2032 1)).teLang = false ∧ (Huursoort.hoeve (t 2032 2)).teLang = true ∧ (Huursoort.losLand (t 2026 1)).teLang = false ∧ (Huursoort.losLand (t 2026 2)).teLang = true := by decide +kernel

/-- Art. 3:217 lid 3–5: moet de hoofdgerechtigde de huur na het einde voortzetten? `toegestemd`: met zijn toestemming aangegaan. `termijnVerstreken`: de huurder stelde een redelijke termijn en hij zweeg. `beschikkingsbevoegd`: de vruchtgebruiker mocht over het goed beschikken (`Vruchtgebruikvoorwaarden.verruimd`); dan geldt
de weigering van lid 3 niet (art. 3:212 lid 2). `hoofdverblijf`: woonruimte waar de huurder woont (art. 7:271–7:277, zie `Samenhang/HuurNaErfpacht.lean`); dan moet hij altijd door. Leeskeuze: weigert hij, dan de hele huur. Andere lezing: "voor zover" laat hem alleen het te lange deel weigeren. -/
@[artikel "3:212" 2, artikel "3:217" 3, artikel "3:217" 4, artikel "3:217" 5]
def art3_217_gestandDoen (bevoegdAangegaan beschikkingsbevoegd toegestemd ongewoneBezwarendeVoorwaarden termijnVerstreken hoofdverblijf : Bool) (h : Huursoort) : Bool :=
  hoofdverblijf || (bevoegdAangegaan && (beschikkingsbevoegd || toegestemd || termijnVerstreken || !(h.teLang || ongewoneBezwarendeVoorwaarden)))

/-- **Een huurder die in het huis woont, mag blijven als de vruchtgebruiker sterft, zelfs als die niet mocht verhuren.** Art. 3:217 lid 5 gaat over iedereen voor wie de hoofdgerechtigde "volgens de vorige leden" niet gebonden is. -/
theorem art3_217_woonruimte (b m t o v : Bool) (h : Huursoort) : art3_217_gestandDoen b m t o v true h = true := rfl

/-- **Een winkel voor tien jaar verhuurd bindt de eigenaar niet, voor vijf jaar wel**, behalve op ongewoon bezwarende voorwaarden. Stemde de eigenaar toe of zweeg hij op de vraag van de huurder, dan is hij toch gebonden. Mocht de vruchtgebruiker niet verhuren, dan nooit. -/
theorem art3_217_winkel (m t v : Bool) (h : Huursoort) : let tien : Huursoort := .bedrijfsruimte { van := Datum.nr ⟨2020, 1, 1⟩, tot := Datum.nr ⟨2030, 1, 1⟩ }; let vijf : Huursoort := .bedrijfsruimte { van := Datum.nr ⟨2020, 1, 1⟩, tot := Datum.nr ⟨2025, 1, 1⟩ }
    art3_217_gestandDoen true false false false false false tien = false ∧ art3_217_gestandDoen true false false false false false vijf = true ∧ art3_217_gestandDoen true false false true false false vijf = false ∧ art3_217_gestandDoen true false true true false false tien = true ∧
    art3_217_gestandDoen true false false true true false tien = true ∧ art3_217_gestandDoen false m t false v false h = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-- **Mocht de vruchtgebruiker het pand zelfs verkopen, dan moet de eigenaar ook een winkelhuur van tien jaar op vreemde voorwaarden uitdienen**: art. 3:212 lid 2 zet de weigering van art. 3:217 lid 3 opzij. Wie alleen mocht verhuren, geeft de huurder die zekerheid niet. -/
theorem art3_212_huurBlijft (t o w : Bool) (h : Huursoort) : let na (v : Vruchtgebruikvoorwaarden) (h : Huursoort) := art3_217_gestandDoen ((Vruchtgebruikhandeling.verhuren true).bevoegd v) v.verruimd t o w false h
    na { magBeschikken := true } h = true ∧ art3_217_gestandDoen ((Vruchtgebruikhandeling.verhuren true).bevoegd { verhuren := some true }) (Vruchtgebruikvoorwaarden.verruimd { verhuren := some true }) false false false false (.gewoon true) = false := by
  refine ⟨?_, by decide⟩
  simp [art3_217_gestandDoen, Vruchtgebruikhandeling.bevoegd, Vruchtgebruikhandeling.bewindLaatToe, Vruchtgebruikvoorwaarden.verruimd]

/-! ## Lasten, misstanden, overdracht en einde (art. 3:220–3:225) -/

/-- Een last of herstelling (art. 3:220 en 3:222 lid 2). -/
@[artikel "3:220" 1, artikel "3:222" 2]
inductive Last where
  | gewoneLastOfHerstelling
  | buitengewoneHerstelling
  /-- Een buitengewone last, zoals een eenmalige heffing; die komt niet volgens art. 3:220 voor rekening van de vruchtgebruiker (art. 3:222 lid 2). -/
  | buitengewoneLast
  deriving DecidableEq, Repr

/-- Art. 3:220 lid 1: is dit voor de vruchtgebruiker? -/
@[artikel "3:220" 1]
def Last.voorVruchtgebruiker (l : Last) : Bool := l == .gewoneLastOfHerstelling

/-- Art. 3:220 lid 1, tweede zin: deed de vruchtgebruiker wat hij bij deze herstelling moet? Is een buitengewone herstelling nodig, dan geeft hij daarvan kennis en laat hij de hoofdgerechtigde haar doen. -/
@[artikel "3:220" 1]
def Last.gemeld (l : Last) (kennisGegeven gelegenheidVerschaft : Bool) : Bool := l != .buitengewoneHerstelling || (kennisGegeven && gelegenheidVerschaft)

/-- Art. 3:220 lid 1, laatste zin: de hoofdgerechtigde is tot geen enkele herstelling verplicht. -/
@[artikel "3:220" 1]
def Last.hoofdgerechtigdeVerplicht : Last → Bool := fun _ => false

/-- **Een dak dat instort hoeft niemand te herstellen.** De vruchtgebruiker moet het wel melden en de eigenaar erbij laten; de eigenaar hoeft niets. Een lekkende kraan repareert de vruchtgebruiker zelf. -/
theorem art3_220_dak (k g : Bool) : let dak := Last.buitengewoneHerstelling
    dak.voorVruchtgebruiker = false ∧ dak.hoofdgerechtigdeVerplicht = false ∧ dak.gemeld k g = (k && g) ∧ Last.gewoneLastOfHerstelling.voorVruchtgebruiker = true ∧ Last.gewoneLastOfHerstelling.gemeld k g = true ∧ Last.buitengewoneLast.voorVruchtgebruiker = false := by cases k <;> cases g <;> decide

/-- Art. 3:220 lid 2: krijgt de hoofdgerechtigde door een beperking van het genot een deel van de vruchten, dan draagt hij naar evenredigheid bij in wat volgens lid 1 voor de vruchtgebruiker is. -/
@[artikel "3:220" 2]
def art3_220_bijdrageHoofdgerechtigde (l : Last) (kosten deelVruchten alleVruchten : Nat) : Nat := if l.voorVruchtgebruiker then kosten * deelVruchten / alleVruchten else 0

/-- **Krijgt de eigenaar een kwart van de huur, dan betaalt hij een kwart van het schilderwerk.** -/
theorem art3_220_kwart : art3_220_bijdrageHoofdgerechtigde .gewoneLastOfHerstelling 1000 25 100 = 250 ∧ art3_220_bijdrageHoofdgerechtigde .gewoneLastOfHerstelling 1000 0 100 = 0 ∧ art3_220_bijdrageHoofdgerechtigde .buitengewoneHerstelling 1000 25 100 = 0 := by decide

/-- Wat de rechtbank bij ernstig tekortschieten kan doen (art. 3:221). -/
@[artikel "3:221" 1, artikel "3:221" 2]
inductive Ingreep where
  | beheerAanHoofdgerechtigde
  | bewind
  /-- Lid 2: bij voorraad, tijdens het geding. -/
  | voorlopigBewind
  deriving DecidableEq, Repr

/-- Art. 3:221 lid 1 en 2: kan de rechtbank dit doen? -/
@[artikel "3:221" 1, artikel "3:221" 2]
def Ingreep.mogelijk (gevorderdDoorHoofdgerechtigde ernstigTekortgeschoten gedingLoopt : Bool) : Ingreep → Bool
  | .voorlopigBewind => gedingLoopt
  | .beheerAanHoofdgerechtigde | .bewind => gevorderdDoorHoofdgerechtigde && ernstigTekortgeschoten

/-- Art. 3:221 lid 3, eerste zin: kan de rechtbank dit voorschrift geven? Voor bewind en voor beheer, als zij het dienstig acht. -/
@[artikel "3:221" 3]
def Ingreep.voorschriftMogelijk (i : Ingreep) (gevorderdDoorHoofdgerechtigde ernstigTekortgeschoten gedingLoopt dienstig : Bool) : Bool := i.mogelijk gevorderdDoorHoofdgerechtigde ernstigTekortgeschoten gedingLoopt && dienstig

/-- **Verwaarloost de vruchtgebruiker het huis ernstig, dan grijpt de rechtbank pas in als de eigenaar dat vordert.** Zolang het geding loopt, kan zij alvast een voorlopig bewind instellen. Bij elke ingreep kan zij voorschriften geven. -/
theorem art3_221_vordering (v e g d : Bool) : [Ingreep.beheerAanHoofdgerechtigde, .bewind].all (fun i => i.mogelijk v e g == (v && e) && i.voorschriftMogelijk v e g d == (v && e && d)) = true ∧ Ingreep.voorlopigBewind.mogelijk v e g = g ∧ Ingreep.voorlopigBewind.voorschriftMogelijk v e g d = (g && d) := by
  cases v <;> cases e <;> cases g <;> cases d <;> decide

/-- Een schuld die op het vruchtgebruik drukt (art. 3:222). -/
@[artikel "3:222" 1, artikel "3:222" 2]
inductive Vruchtgebruikschuld where
  /-- Lid 1: een schuld van een nalatenschap, onderneming of soortgelijke algemeenheid in vruchtgebruik. -/
  | vanAlgemeenheid
  /-- Lid 2: een buitengewone last op bepaalde goederen in vruchtgebruik. -/
  | buitengewoneLastOpGoed
  /-- Iets anders, zoals een gewone schuld van de eigenaar van één huis in vruchtgebruik. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 3:222: kan de hoofdgerechtigde verlangen dat deze schuld uit de goederen in vruchtgebruik wordt voldaan? -/
@[artikel "3:222" 1, artikel "3:222" 2]
def Vruchtgebruikschuld.uitGoederen (s : Vruchtgebruikschuld) : Bool := s != .andere

/-- Iemand betaalde zo'n schuld uit eigen middelen (art. 3:222). -/
@[artikel "3:222" 1, artikel "3:222" 2]
structure Schuldbetaling where
  schuld : Vruchtgebruikschuld
  door : Vruchtgebruikzijde
  bedrag : Nat
  betaaldOp : Dag
  deriving DecidableEq, Repr

/-- Art. 3:222: wat hij op dag `op` op grond van dit artikel kan terugvragen. De hoofdgerechtigde meteen, met rente vanaf de dag van betaling; de vruchtgebruiker "eerst bij het einde van het vruchtgebruik", en over rente voor hem zegt het lid niets. Is het vruchtgebruik bij de betaling al geëindigd, dan geeft dit artikel niets meer: er is geen vruchtgebruik waaruit kan worden teruggegeven. Leeskeuze: wie vóór het einde betaalde, houdt zijn vordering daarna, en de rente loopt door.
Andere lezing: "uit het vruchtgebruik" betekent dat hij het vóór het einde moet vragen. `rente`: de rente over het bedrag van de ene dag tot de andere. `none`: (nog) niets. -/
@[artikel "3:222" 1, artikel "3:222" 2]
def Schuldbetaling.terug (b : Schuldbetaling) (rente : Dag → Dag → Nat) (einde : Option Dag) (op : Dag) : Option Nat :=
  if !b.schuld.uitGoederen || decide (op < b.betaaldOp) || einde.any (· ≤ b.betaaldOp) then none else match b.door with
    | .hoofdgerechtigde => some (b.bedrag + rente b.betaaldOp op)
    | .vruchtgebruiker => if einde.any (· ≤ op) then some b.bedrag else none
    | .ander => none

/-- **Betaalt de eigenaar een schuld van de nalatenschap, dan krijgt hij die meteen terug met rente; de vruchtgebruiker wacht tot het einde en krijgt geen rente.** Voor een buitengewone last op één huis geldt hetzelfde, voor een gewone schuld van de eigenaar niet. Betaalt een van hen pas als het vruchtgebruik voorbij is, dan geeft dit artikel niets. -/
theorem art3_222_voorschot : let terug (s : Vruchtgebruikschuld) (z : Vruchtgebruikzijde) (einde : Option Dag) (op : Dag) := Schuldbetaling.terug ⟨s, z, 1000, 100⟩ (fun van tot => tot - van) einde op
    terug .vanAlgemeenheid .hoofdgerechtigde none 100 = some 1000 ∧ terug .vanAlgemeenheid .hoofdgerechtigde none 130 = some 1030 ∧ terug .vanAlgemeenheid .hoofdgerechtigde none 99 = none ∧ terug .buitengewoneLastOpGoed .hoofdgerechtigde none 130 = some 1030 ∧ terug .andere .hoofdgerechtigde none 130 = none ∧
    terug .vanAlgemeenheid .vruchtgebruiker none 130 = none ∧ terug .vanAlgemeenheid .vruchtgebruiker (some 200) 199 = none ∧ terug .vanAlgemeenheid .vruchtgebruiker (some 200) 200 = some 1000 ∧ terug .andere .vruchtgebruiker (some 200) 200 = none ∧ terug .vanAlgemeenheid .ander (some 200) 200 = none ∧
    terug .vanAlgemeenheid .hoofdgerechtigde (some 200) 300 = some 1200 ∧ terug .vanAlgemeenheid .hoofdgerechtigde (some 101) 130 = some 1030 ∧ [100, 50].all (fun e => terug .vanAlgemeenheid .hoofdgerechtigde (some e) 130 == none && terug .vanAlgemeenheid .vruchtgebruiker (some e) 130 == none) = true ∧
    [Vruchtgebruikschuld.vanAlgemeenheid, .buitengewoneLastOpGoed, .andere].map (·.uitGoederen) = [true, true, false] := by decide

/-- Een overgedragen vruchtgebruik (art. 3:223). -/
@[artikel "3:223"]
structure OvergedragenVruchtgebruik where
  oorspronkelijk : Vruchtgebruiker
  gevestigd : Dag
  /-- De duur die bij de vestiging is afgesproken. -/
  afgesproken : Option Dag
  voorwaarden : Vruchtgebruikvoorwaarden
  deriving DecidableEq, Repr

/-- De dag waarop het bij de koper eindigt: "zonder dat daardoor de duur van het recht gewijzigd wordt". De dood van de verkoper telt, niet die van de koper, en de afgesproken duur blijft gelden. -/
@[artikel "3:223"]
def OvergedragenVruchtgebruik.einde (o : OvergedragenVruchtgebruik) : Option Dag := o.oorspronkelijk.einde o.gevestigd o.afgesproken

/-- Art. 3:223, derde zin: de ruimere bevoegdheid tot "vervreemding, verbruik of vertering" gaat niet mee; de bevoegdheid om te verhuren, te innen of te stemmen wel. Leeskeuze: ook de bevoegdheid om te bezwaren blijft achter, omdat zij in dezelfde verlening zit (art. 3:212 lid 2). Andere lezing: de zin noemt bezwaren niet, dus gaat die mee. Let op: verbruiken staat niet in deze voorwaarden, omdat `Vruchtgebruikhandeling.gebruiken` zelf de regels van de akte meekrijgt; voor verbruik door de verkrijger geldt `art3_223_verkrijgerVerbruikt`. -/
@[artikel "3:223"]
def OvergedragenVruchtgebruik.voorwaardenVerkrijger (o : OvergedragenVruchtgebruik) : Vruchtgebruikvoorwaarden := { o.voorwaarden with magBeschikken := false, magVerteren := false }

/-- Art. 3:223, derde zin: mag de verkrijger het goed verbruiken? Laten de regels van de vestiging meer toe dan de wet, dan helpt dat hem niet; een verbod geldt ook voor hem. -/
@[artikel "3:223"]
def art3_223_verkrijgerVerbruikt (regels : Option Bool) (volgensAard volgensGewoonten : Bool) : Bool := (Vruchtgebruikhandeling.gebruiken none volgensAard volgensGewoonten).bevoegd && regels.getD true

/-- **Wie een vruchtgebruik koopt, koopt een recht op andermans leven**, en mag het huis niet verkopen of bezwaren zonder toestemming, ook al mocht de verkoper dat. -/
theorem art3_223_koper (o : OvergedragenVruchtgebruik) (d : Dag) (h : o.oorspronkelijk = .mens (some d)) (ha : o.afgesproken = none) (ht : o.voorwaarden.toestemmingOfMachtiging = false) :
    o.einde = some d ∧ (Vruchtgebruikhandeling.vervreemden false false).bevoegd o.voorwaardenVerkrijger = false ∧ Vruchtgebruikhandeling.bezwaren.bevoegd o.voorwaardenVerkrijger = false ∧ Vertering.verteren.mag o.voorwaardenVerkrijger = false := by
  simp [OvergedragenVruchtgebruik.einde, OvergedragenVruchtgebruik.voorwaardenVerkrijger, Vruchtgebruikvoorwaarden.verruimd, Vruchtgebruiker.einde, eerste, Vertering.mag, Vruchtgebruikhandeling.bevoegd, h, ha, ht]

/-- **Vruchtgebruik voor tien jaar eindigt ook bij de koper na tien jaar, en wat de akte over verhuren en stemmen zegt, geldt ook voor hem.** Mocht de verkoper het bos kappen terwijl dat niet gebruikelijk is, dan mag de koper dat niet. -/
theorem art3_223_tienJaar (a g : Bool) : let o : OvergedragenVruchtgebruik := { oorspronkelijk := .mens none, gevestigd := 0, afgesproken := some 3652, voorwaarden := { magBeschikken := true, magVerteren := true, verhuren := some true, stemmen := some true } }
    o.einde = some 3652 ∧ o.einde = (Vruchtgebruiker.mens none).einde 0 (some 3652) ∧ (Vruchtgebruikhandeling.verhuren true).bevoegd o.voorwaardenVerkrijger = true ∧ (Vruchtgebruikhandeling.stemmen false).bevoegd o.voorwaardenVerkrijger = true ∧ (Vruchtgebruikhandeling.vervreemden false false).bevoegd o.voorwaarden = true ∧
    (Vruchtgebruikhandeling.vervreemden false false).bevoegd o.voorwaardenVerkrijger = false ∧ art3_223_verkrijgerVerbruikt (some true) a g = (a && g) ∧ art3_223_verkrijgerVerbruikt none a g = (a && g) ∧ art3_223_verkrijgerVerbruikt (some false) a g = false := by cases a <;> cases g <;> decide

/-- Wie na een overdracht voor de plichten uit het vruchtgebruik kan worden aangesproken (art. 3:223, tweede zin). -/
@[artikel "3:223"]
inductive Vruchtgebruikschuldenaar where
  | oorspronkelijkeVruchtgebruiker | verkrijger
  deriving DecidableEq, Repr

/-- Art. 3:223, tweede zin: wie de hoofdgerechtigde voor welk bedrag kan aanspreken: ieder voor het geheel. `uitVruchtgebruik`: de verplichting komt uit het vruchtgebruik voort. Zonder overdracht is er alleen de oorspronkelijke vruchtgebruiker. -/
@[artikel "3:223"]
def art3_223_aansprakelijk (overgedragen uitVruchtgebruik : Bool) (bedrag : Nat) : List (Vruchtgebruikschuldenaar × Nat) :=
  if !uitVruchtgebruik then [] else (.oorspronkelijkeVruchtgebruiker, bedrag) :: if overgedragen then [(.verkrijger, bedrag)] else []

/-- **Wie zijn vruchtgebruik verkoopt, blijft voor de hele schade aan het huis aansprakelijk, naast de koper.** Voor een andere schuld van de koper niet. -/
theorem art3_223_verkoperBlijft (n : Nat) (o : Bool) : art3_223_aansprakelijk true true n = [(.oorspronkelijkeVruchtgebruiker, n), (.verkrijger, n)] ∧ art3_223_aansprakelijk false true n = [(.oorspronkelijkeVruchtgebruiker, n)] ∧ art3_223_aansprakelijk o false n = [] := ⟨rfl, rfl, rfl⟩

/-- Art. 3:224: wil hij om de lasten en verplichtingen van zijn recht af, dan moet de hoofdgerechtigde meewerken aan afstand op zijn kosten. -/
@[artikel "3:224"]
def art3_224_medewerkingVerplicht (vanwegeLasten opKostenVruchtgebruiker : Bool) : Bool := vanwegeLasten && opKostenVruchtgebruiker

/-- Wie de goederen aan het einde onder zich heeft (art. 3:225). -/
@[artikel "3:225"]
inductive Houder225 where
  | vruchtgebruiker | rechtverkrijgende | ander
  deriving DecidableEq, Repr

/-- Art. 3:225: moet hij de goederen op dag `op` ter beschikking van de hoofdgerechtigde stellen? Na het einde, ook als hij rechtverkrijgende van de vruchtgebruiker is, zoals een erfgenaam. -/
@[artikel "3:225"]
def art3_225_terBeschikkingStellen (h : Houder225) (einde : Option Dag) (op : Dag) : Bool := h != .ander && einde.any (· ≤ op)

/-- **Sterft de vruchtgebruiker, dan moeten zijn erfgenamen het huis aan de eigenaar geven.** Wil hij er eerder van af, dan werkt de eigenaar mee als het hem om de lasten gaat en hij de kosten betaalt. -/
theorem art3_225_erfgenamen (d : Dag) (h : Houder225) (b : Bool) : art3_225_terBeschikkingStellen .rechtverkrijgende ((Vruchtgebruiker.mens (some d)).einde 0) d = true ∧ art3_225_terBeschikkingStellen .vruchtgebruiker (some (d + 1)) d = false ∧ art3_225_terBeschikkingStellen .vruchtgebruiker (some d) d = true ∧
    art3_225_terBeschikkingStellen h none d = false ∧ art3_225_terBeschikkingStellen .ander (some d) d = false ∧ art3_224_medewerkingVerplicht true b = b ∧ art3_224_medewerkingVerplicht false b = false := by
  cases h <;> cases b <;> simp [art3_225_terBeschikkingStellen, art3_224_medewerkingVerplicht, Vruchtgebruiker.einde, eerste]

/-! ## Gebruik en bewoning (art. 3:226) -/

/-- De rechten van art. 3:226 naast vruchtgebruik. Lid 2 en 3 gaan over wie "enkel" het ene of het andere recht heeft; wie beide heeft, heeft de bevoegdheden van allebei. -/
@[artikel "3:226" 1, artikel "3:226" 2, artikel "3:226" 3]
inductive GebruikVorm where
  | vruchtgebruik
  /-- Lid 2: gebruiken, en vruchten voor zover hij en zijn gezin die nodig hebben. -/
  | gebruik
  /-- Lid 3: de woning met zijn gezin bewonen. -/
  | bewoning
  | gebruikEnBewoning
  deriving DecidableEq, Repr

/-- De vruchten die hij mag houden. `behoefte`: wat hij en zijn gezin nodig hebben. -/
@[artikel "3:226" 2, artikel "3:226" 3]
def GebruikVorm.vruchten (g : GebruikVorm) (opbrengst behoefte : Nat) : Nat := match g with
  | .vruchtgebruik => opbrengst
  | .gebruik | .gebruikEnBewoning => min opbrengst behoefte
  | .bewoning => 0

/-- Art. 3:226 lid 4: overdragen, bezwaren of aan een ander laten kan alleen bij vruchtgebruik (art. 3:223). -/
@[artikel "3:226" 1, artikel "3:226" 4]
def GebruikVorm.overTeDragenOfTeVerhuren (g : GebruikVorm) : Bool := g == .vruchtgebruik

/-- Art. 3:226 lid 1 en 4: mag de rechthebbende deze handeling alleen? De regels van vruchtgebruik gelden ook bij gebruik en bewoning, maar de zaak aan een ander verhuren kan dan niet. Leeskeuze: ook niet met toestemming van de eigenaar, omdat lid 4 geen uitzondering noemt. Andere lezing: via lid 1 geldt ook art. 3:207 lid 2, en kunnen zij het samen wel. -/
@[artikel "3:226" 1, artikel "3:226" 4]
def GebruikVorm.bevoegd (g : GebruikVorm) (h : Vruchtgebruikhandeling) (v : Vruchtgebruikvoorwaarden := {}) : Bool := match h with
  | .verhuren _ => g.overTeDragenOfTeVerhuren && h.bevoegd v
  | _ => h.bevoegd v

/-- Art. 3:226 lid 1: wanneer het recht eindigt: zoals vruchtgebruik (art. 3:203), bij alle vormen. -/
@[artikel "3:226" 1]
def GebruikVorm.einde (_g : GebruikVorm) (v : Vruchtgebruiker) (gevestigd : Dag) (afgesproken : Option Dag := none) : Option Dag := v.einde gevestigd afgesproken

/-- **Wie een woonrecht heeft en naar een verpleeghuis gaat, mag het huis niet verhuren; een vruchtgebruiker mag dat vaak wel.** In de gekozen lezing helpt het ook niet als de eigenaar het goedvindt (zie `GebruikVorm.bevoegd`). Beheren mag ieder van hen, en het recht eindigt net als vruchtgebruik bij de dood. -/
theorem art3_226_verpleeghuis (d g : Dag) (b : Bool) : [GebruikVorm.gebruik, .bewoning, .gebruikEnBewoning].all (fun r => !r.overTeDragenOfTeVerhuren && !r.bevoegd (.verhuren b) && !r.bevoegd (.verhuren b) { toestemmingOfMachtiging := true, verhuren := some true } && r.bevoegd .beheren && !r.bevoegd .bestemmingWijzigen) = true ∧
    GebruikVorm.vruchtgebruik.bevoegd (.verhuren false) = true ∧ GebruikVorm.vruchtgebruik.bevoegd (.verhuren true) = false ∧ GebruikVorm.vruchtgebruik.overTeDragenOfTeVerhuren = true ∧ GebruikVorm.bewoning.einde (.mens (some d)) g = some d ∧ GebruikVorm.gebruik.einde (.mens none) g (some d) = some d := by
  refine ⟨by cases b <;> decide, by decide, by decide, rfl, rfl, rfl⟩

/-- **Van de appelboom mag wie een recht van gebruik heeft, eten wat zijn gezin nodig heeft; wie alleen mag wonen, krijgt er geen.** De vruchtgebruiker mag de rest ook verkopen. -/
theorem art3_226_appels : [GebruikVorm.vruchtgebruik, .gebruik, .gebruikEnBewoning, .bewoning].map (·.vruchten 100 30) = [100, 30, 30, 0] ∧ GebruikVorm.gebruik.vruchten 20 30 = 20 := by decide

end Wetgeving.BurgerlijkWetboek
