import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Conformiteit

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 3: als de verkoper tekortschiet (art. 7:19a–7:25)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Te late levering loopt via `Tekortkoming` van Boek 6. Een gebrek geeft eerst herstel of vervanging (art. 7:21) en daarna, bij consumentenkoop, ontbinding of een lagere prijs (art. 7:22). Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Te laat geleverd (art. 7:19a) -/

/-- Een consumentenkoop die te laat wordt geleverd (art. 7:19a). -/
@[artikel "7:19a" 1, artikel "7:19a" 2]
structure LateLevering where
  /-- De laatste dag volgens art. 7:9 lid 4. -/
  uiterlijk : Dag
  geleverd : Option Dag := none
  /-- Lid 1: een aanmaning: hoe zij aankwam, de laatste dag van de gestelde termijn en of die redelijk is. -/
  aanmaning : Option (Bezorging × Dag × Bool) := none
  /-- Lid 2 a: de dag waarop de verkoper weigerde te leveren. -/
  geweigerd : Option Dag := none
  /-- Lid 2 b: levering binnen de afgesproken termijn is essentieel, gelet op alle omstandigheden. -/
  termijnEssentieel : Bool := false
  /-- Lid 2 c: de dag waarvan de koper vóór het sluiten zei dat levering dan essentieel is. -/
  meegedeeldeDag : Option Dag := none
  /-- Waardoor de levering uitblijft; zonder toerekening is er geen verzuim (art. 6:81). -/
  oorzaak : Oorzaak := { schuld := true }
  deriving DecidableEq, Repr

/-- Art. 7:19a lid 1 en 2: waardoor de verkoper in verzuim komt. Leeskeuze: de aanmaning hoeft hier niet schriftelijk te zijn; art. 6:82 eist dat wel, maar art. 7:19a noemt die eis niet en is de bijzondere regel. -/
@[artikel "7:19a" 1, artikel "7:19a" 2]
def LateLevering.gronden (l : LateLevering) : List Verzuimgrond :=
  (l.aanmaning.map fun (b, tot, redelijk) => Verzuimgrond.ingebrekestelling (.aanmaning .schriftelijk b tot redelijk)).toList ++ (l.geweigerd.map Verzuimgrond.mededeling).toList ++
    (if l.termijnEssentieel then [.termijn l.uiterlijk] else []) ++ (l.meegedeeldeDag.map fun d => Verzuimgrond.termijn d).toList

/-- De late levering als tekortkoming van Boek 6. Een weigering vóór de leverdag werkt meteen: lid 2 onder a noemt geen wachttijd, en de gevolgen treden dan vervroegd in (art. 6:80 lid 1 onder b). -/
@[artikel "7:19a" 1, artikel "7:19a" 2]
def LateLevering.tekortkoming (l : LateLevering) : Tekortkoming :=
  { opeisbaar := min l.uiterlijk (l.meegedeeldeDag.getD l.uiterlijk), nagekomen := l.geleverd, oorzaak := l.oorzaak, gronden := l.gronden, vervroeging := l.geweigerd.map Vervroeging.mededeling }

/-- Art. 7:19a lid 3: wat de verkoper na ontbinding terugbetaalt en uiterlijk wanneer: alles wat de koper betaalde, zoals bij volledige ontbinding (art. 6:271), en "onverwijld". `onverwijldeDagen`: hoeveel dagen daar hier voor nodig zijn (oordeel). -/
@[artikel "7:19a" 3]
def art7_19a_lid3_terug (r : Ruil) (ontbonden onverwijldeDagen : Dag) : Nat × Dag := ((r.ongedaan r.delen).1, ontbonden + onverwijldeDagen)

/-- **Is de bank er na de afgesproken dag nog niet, dan moet de klant de winkel eerst nog een redelijke termijn geven; een trouwjurk moet er op de dag zelf zijn.** Een afgesproken leverdag geeft hier, anders dan volgens art. 6:83 onder a, niet vanzelf verzuim. -/
theorem art7_19a_trouwjurk : let b : Bezorging := ⟨some 105, 105, false, none⟩; let bank : LateLevering := { uiterlijk := 100, aanmaning := some (b, 115, true) }
    bank.tekortkoming.magOntbinden 115 true = false ∧ bank.tekortkoming.magOntbinden 116 true = true ∧ { bank with aanmaning := none }.tekortkoming.magOntbinden 999 true = false ∧ { bank with geleverd := some 110 }.tekortkoming.magOntbinden 116 true = false ∧
    { bank with aanmaning := none, termijnEssentieel := true }.tekortkoming.magOntbinden 101 true = true ∧ { bank with aanmaning := none, termijnEssentieel := true }.tekortkoming.magOntbinden 100 true = false ∧
    { bank with aanmaning := none, meegedeeldeDag := some 90 }.tekortkoming.magOntbinden 91 true = true ∧ { bank with aanmaning := none, geweigerd := some 102 }.tekortkoming.magOntbinden 102 true = true ∧ { bank with aanmaning := some (b, 115, false) }.tekortkoming.magOntbinden 999 true = false ∧
    (Tekortkoming.magOntbinden { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 100] } 101 true) = true := by decide

/-- **Zegt de winkel op dag 50 dat zij de bank van dag 100 niet zal leveren, dan kan de klant er meteen van af** en hoeft hij niet tot dag 100 te wachten (lid 2 onder a). Levert zij toch op tijd voordat hij ontbindt, dan is er niets meer om over te klagen. -/
theorem art7_19a_lid2_weigering : let l : LateLevering := { uiterlijk := 100, geweigerd := some 50 }
    [49, 50, 60, 100, 101].map (l.tekortkoming.magOntbinden · true) = [false, true, true, true, true] ∧ l.tekortkoming.magOntbinden 60 false = false ∧ l.tekortkoming.schadeplichtig 60 = true ∧ { l with geleverd := some 100 }.tekortkoming.magOntbinden 101 true = false ∧
    { l with geweigerd := none }.tekortkoming.magOntbinden 60 true = false := by decide

/-- **Na ontbinding wegens te late levering krijgt de klant alles terug, en meteen**, ook als een deel al was geleverd. Anders dan bij een gebrek (art. 7:22 lid 7) wacht de betaling niet tot de verkoper de zaak of een verzendbewijs heeft. -/
theorem art7_19a_allesTerug (r : Ruil) (h : 0 < r.delen) (o n : Dag) : art7_19a_lid3_terug r o n = (r.betaald, o + n) := by simp [art7_19a_lid3_terug, (art6_271_allesTerug r h).2]

/-! ## Lasten opheffen, leveren, herstellen, vervangen (art. 7:20 en 7:21) -/

/-- Art. 7:20 lid 1: kan de koper eisen dat de last of beperking wordt opgeheven? -/
@[artikel "7:20" 1]
def art7_20_opheffen (l : Koopbelasting) (redelijkerwijsMogelijk : Bool) : Bool := l.magNiet && redelijkerwijsMogelijk

/-- Art. 7:15 met 7:6 lid 1: de last, als de verkoper in een beding niet voor lasten instaat. Bij een consumentenkoop is dat beding vernietigbaar en telt het niet meer als de koper het vernietigt. Anders geldt het, binnen de grens van art. 7:15 lid 2. -/
@[artikel "7:6" 1, artikel "7:15" 1]
def Koopbelasting.metBeding (l : Koopbelasting) (consumentenkoop vernietigd : Bool) : Koopbelasting :=
  let g := ({ consumentenkoop := consumentenkoop, artikel := some "15" } : Koopbeding).geldigheid
  { l with uitgesloten := g == .geldig || (g == .vernietigbaar && !vernietigd) }

/-- **"Lasten zijn voor uw rekening" houdt bij een consument geen stand als hij het beding vernietigt**; een bedrijf zit eraan vast, behalve bij een last die in het register hoorde en er niet stond. -/
theorem art7_15_consument (v c : Bool) : (({} : Koopbelasting).metBeding true true).magNiet = true ∧ (({} : Koopbelasting).metBeding true false).magNiet = false ∧ (({} : Koopbelasting).metBeding false v).magNiet = false ∧
    (({ feit := some .rechtshandeling } : Koopbelasting).metBeding c v).magNiet = true ∧ (({ uitdrukkelijkAanvaard := true } : Koopbelasting).metBeding c v).magNiet = false := by cases v <;> cases c <;> decide

/-- Een gebrek in het geleverde en wat herstel in de weg kan staan (art. 7:20 lid 2 en 7:21). -/
@[artikel "7:20" 2, artikel "7:21" 1, artikel "7:21" 4, artikel "7:21" 5]
structure Koopgebrek where
  consumentenkoop : Bool := true
  /-- De koper kan zich erop beroepen dat het geleverde niet aan de overeenkomst beantwoordt (`Conformiteit.lean`). -/
  beroep : Bool := true
  /-- Art. 7:20 lid 2: een schending van rechten van derden, zoals een octrooi, beperkt het gebruik dat art. 7:18 belooft. -/
  rechtVanDerde : Bool := false
  /-- Er ontbreekt iets. -/
  ietsOntbreekt : Bool := false
  /-- Lid 1 c: de afwijking is te gering om vervanging te rechtvaardigen. -/
  teGering : Bool := false
  /-- Lid 1 c: de zaak ging verloren of achteruit door slechte zorg, nadat de koper met teruggave rekening moest houden. -/
  slechtBewaard : Bool := false
  /-- Lid 1 b: de verkoper kan redelijkerwijs herstellen. -/
  herstelRedelijkerwijs : Bool := true
  /-- Lid 4. -/
  herstelOnmogelijk : Bool := false
  vervangingOnmogelijk : Bool := false
  /-- Lid 5: de kosten staan in geen verhouding tot die van een ander recht van de koper, gelet op de waarde, de afwijking en de overlast. -/
  herstelOnevenredig : Bool := false
  vervangingOnevenredig : Bool := false
  deriving DecidableEq, Repr

namespace Koopgebrek

/-- Heeft de koper de rechten van art. 7:21? Art. 7:20 lid 2 geeft ze een consument ook bij een inbreuk op rechten van derden. -/
@[artikel "7:20" 2, artikel "7:21" 1]
def geeftRecht (g : Koopgebrek) : Bool := g.beroep || (g.consumentenkoop && g.rechtVanDerde)

/-- Art. 7:21 lid 1 a: aflevering van het ontbrekende. -/
@[artikel "7:21" 1]
def magOntbrekende (g : Koopgebrek) : Bool := g.geeftRecht && g.ietsOntbreekt

/-- Art. 7:21 lid 1 b, 4 en 5: herstel. Bij consumentenkoop vervalt het alleen als het onmogelijk of onevenredig is. -/
@[artikel "7:21" 1, artikel "7:21" 4, artikel "7:21" 5]
def magHerstel (g : Koopgebrek) : Bool := g.geeftRecht && if g.consumentenkoop then !g.herstelOnmogelijk && !g.herstelOnevenredig else g.herstelRedelijkerwijs

/-- Art. 7:21 lid 1 c, 4 en 5: vervanging. -/
@[artikel "7:21" 1, artikel "7:21" 4, artikel "7:21" 5]
def magVervanging (g : Koopgebrek) : Bool := g.geeftRecht && if g.consumentenkoop then !g.vervangingOnmogelijk && !g.vervangingOnevenredig else !g.teGering && !g.slechtBewaard

end Koopgebrek

/-- **Een consument kiest zelf tussen reparatie en een nieuwe, een bedrijf krijgt voor een klein krasje geen nieuwe.** Pas als het een onmogelijk of buiten verhouding duur is, blijft het andere over. -/
theorem art7_21_keuze : ({ teGering := true } : Koopgebrek).magVervanging = true ∧ ({ teGering := true, consumentenkoop := false } : Koopgebrek).magVervanging = false ∧ ({ slechtBewaard := true, consumentenkoop := false } : Koopgebrek).magVervanging = false ∧
    ({ vervangingOnevenredig := true } : Koopgebrek).magVervanging = false ∧ ({ vervangingOnevenredig := true } : Koopgebrek).magHerstel = true ∧ ({ herstelOnmogelijk := true } : Koopgebrek).magHerstel = false ∧ ({ herstelOnevenredig := true } : Koopgebrek).magHerstel = false ∧
    ({ vervangingOnmogelijk := true } : Koopgebrek).magVervanging = false ∧ ({ consumentenkoop := false, herstelRedelijkerwijs := false } : Koopgebrek).magHerstel = false ∧ ({ herstelRedelijkerwijs := false } : Koopgebrek).magHerstel = true ∧ ({ ietsOntbreekt := true } : Koopgebrek).magOntbrekende = true ∧
    ({} : Koopgebrek).magOntbrekende = false := by decide

/-- **Een telefoon die door een octrooi van een ander niet mag worden gebruikt, is voor een consument gewoon gebrekkig.** Een last die de koper aanvaardde, hoeft niet weg. -/
theorem art7_20_octrooi (r : Bool) : ({ beroep := false, rechtVanDerde := true } : Koopgebrek).magVervanging = true ∧ ({ beroep := false, rechtVanDerde := true, consumentenkoop := false } : Koopgebrek).magVervanging = false ∧ art7_20_opheffen {} true = true ∧ art7_20_opheffen {} false = false ∧
    art7_20_opheffen { uitdrukkelijkAanvaard := true } r = false := by cases r <;> decide

/-- Kosten rond herstel en vervanging (art. 7:21 lid 2, 7 en 8). -/
@[artikel "7:21" 2, artikel "7:21" 7, artikel "7:21" 8]
inductive Herstelkosten where
  /-- Lid 2: aflevering, herstel of vervanging zelf. -/
  | nakoming
  /-- Lid 7: het terugnemen van de zaak. -/
  | terugname
  /-- Lid 7: het normale gebruik vóór de vervanging. -/
  | eerderGebruik
  /-- Lid 8: verwijderen en opnieuw installeren. `volgensAardEnDoel`: de zaak was goed geïnstalleerd, voordat het gebrek bleek. Leeskeuze: die eis geldt ook bij vervanging, want "deze zaak" wijst terug naar de zo geïnstalleerde zaak; art. 14 lid 3 van Richtlijn (EU) 2019/771 zegt "deze goederen".
  Andere lezing: naar de letter staat de eis alleen bij herstel. -/
  | uitbouwEnInbouw (volgensAardEnDoel : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:21 lid 2, 7 en 8: zijn de kosten voor de verkoper? Lid 7 en 8 gelden alleen bij consumentenkoop. -/
@[artikel "7:21" 2, artikel "7:21" 7, artikel "7:21" 8]
def Herstelkosten.voorVerkoper (k : Herstelkosten) (consumentenkoop : Bool) : Bool := match k with
  | .nakoming => true
  | .terugname | .eerderGebruik => consumentenkoop
  | .uitbouwEnInbouw goed => consumentenkoop && goed

/-- **Zijn de tegels gebrekkig, dan betaalt de winkel ook het uitbreken en opnieuw leggen.** Voor drie jaar wassen met de kapotte machine hoeft de klant niets te betalen. Een bedrijf krijgt via dit artikel alleen de reparatie zelf gratis. -/
theorem art7_21_tegels (c : Bool) : (Herstelkosten.uitbouwEnInbouw true).voorVerkoper true = true ∧ (Herstelkosten.uitbouwEnInbouw false).voorVerkoper true = false ∧ (Herstelkosten.uitbouwEnInbouw true).voorVerkoper false = false ∧ Herstelkosten.eerderGebruik.voorVerkoper c = c ∧ Herstelkosten.terugname.voorVerkoper c = c ∧
    Herstelkosten.nakoming.voorVerkoper c = true := by cases c <;> decide

/-- Hoe de verkoper het gebrek verhelpt (art. 7:21 lid 7). -/
@[artikel "7:21" 7]
inductive Verhelpwijze where
  | herstel | vervanging
  deriving DecidableEq, Repr

/-- Art. 7:21 lid 7, eerste zin: moet de koper de zaak hiervoor ter beschikking van de verkoper stellen? Alleen bij consumentenkoop, en als hij dit herstel of deze vervanging kan eisen. -/
@[artikel "7:21" 7]
def Koopgebrek.moetAfstaan (g : Koopgebrek) (w : Verhelpwijze) : Bool := g.consumentenkoop && match w with
  | .herstel => g.magHerstel
  | .vervanging => g.magVervanging

/-- Art. 7:21 lid 7 met 6:58: geeft de koper de zaak vanaf dag `van` niet mee, dan komt hij zelf in verzuim, als de verkoper zonder haar niet kan nakomen (`zaakNodig`) en het hem is toe te rekenen. -/
@[artikel "7:21" 7, artikel "6:58"]
def Koopgebrek.nietAfgestaan (g : Koopgebrek) (w : Verhelpwijze) (van : Dag) (zaakNodig toerekenbaar : Bool) : Option Schuldeisersverzuim := if g.moetAfstaan w then some { grond := .verhindering zaakNodig toerekenbaar, van := van } else none

/-- **Wie zijn kapotte wasmachine niet meegeeft, kan de winkel niet verwijten dat zij niet is gerepareerd**: zolang is de winkel niet in verzuim (art. 6:61). Kan hij er niets aan doen, of kan de winkel gewoon alvast een nieuwe sturen, dan komt hij zelf niet in verzuim (art. 6:58). Is herstel onmogelijk, dan hoeft hij haar alleen voor vervanging af te staan. Voor een koop tussen bedrijven staat deze plicht hier niet. -/
theorem art7_21_lid7_meegeven (t : Tekortkoming) (van d : Dag) (w : Verhelpwijze) (r : Bool) (h : van ≤ d) : { t with schuldeiser := ({} : Koopgebrek).nietAfgestaan w van true true }.inVerzuim d = false ∧ ({ consumentenkoop := false } : Koopgebrek).nietAfgestaan w van r r = none ∧
    ({ herstelOnmogelijk := true } : Koopgebrek).moetAfstaan .herstel = false ∧ ({ herstelOnmogelijk := true } : Koopgebrek).moetAfstaan .vervanging = true ∧ ({ vervangingOnmogelijk := true } : Koopgebrek).moetAfstaan .vervanging = false ∧ (({} : Koopgebrek).nietAfgestaan w van true false).any (·.op d) = false ∧ (({} : Koopgebrek).nietAfgestaan w van false true).any (·.op d) = false := by
  refine ⟨Tekortkoming.art6_61_geenVerzuim _ ⟨.verhindering true true, van, none⟩ d (by cases w <;> rfl) (by simp [Schuldeisersverzuim.op, Schuldeisersgrond.geldt, h]), by cases w <;> rfl, rfl, rfl, rfl, by cases w <;> rfl, by cases w <;> rfl⟩

/-- Art. 7:21 lid 3: komt de verkoper zijn plicht goed na: binnen een redelijke termijn en zonder ernstige overlast voor de koper? Allebei zijn een oordeel, "mede gelet op de aard van de zaak en op het bijzondere gebruik van de zaak dat bij de overeenkomst is voorzien". -/
@[artikel "7:21" 3]
def art7_21_lid3_goed (binnenRedelijkeTermijn ernstigeOverlast : Bool) : Bool := binnenRedelijkeTermijn && !ernstigeOverlast

/-- Art. 7:21 lid 6: wat de consument op de verkoper kan verhalen als hij de zaak op dag `d` door een ander laat herstellen: de kosten, als de verkoper haar "niet binnen een redelijke tijd nadat hij daartoe door de koper schriftelijk is aangemaand" heeft hersteld. `redelijkeDagen`: die redelijke tijd
(oordeel), geteld vanaf de dag nadat de aanmaning de verkoper bereikte. De aanmaning hoeft zelf geen termijn te noemen; een te korte termijn maakt haar niet ongeldig. Dat is anders dan bij art. 6:82. -/
@[artikel "7:21" 6]
def Koopgebrek.verhaalHerstel (g : Koopgebrek) (vorm : Verklaringsvorm) (aanmaning : Bezorging) (redelijkeDagen : Nat) (hersteld : Option Dag) (d : Dag) (kosten : Nat) : Nat :=
  if g.consumentenkoop && g.magHerstel && vorm.voldoet true && aanmaning.werktOp.any (fun b => decide (b + redelijkeDagen < d)) && !hersteld.any (· ≤ d) then kosten else 0

/-- **Eerst schriftelijk aanmanen, dan pas naar een andere reparateur.** Bellen is niet genoeg, en een brief die nooit aankwam ook niet. Voor een koop tussen bedrijven staat deze weg hier niet. -/
theorem art7_21_lid6_reparateur (k : Nat) : let b : Bezorging := ⟨some 10, 10, false, none⟩
    ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 25 k = k ∧ ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 24 k = 0 ∧ ({} : Koopgebrek).verhaalHerstel .mondeling b 14 none 25 k = 0 ∧ ({} : Koopgebrek).verhaalHerstel .schriftelijk ⟨none, 10, false, none⟩ 14 none 25 k = 0 ∧
    ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 (some 25) 25 k = 0 ∧ ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 (some 26) 25 k = k ∧ ({ herstelOnmogelijk := true } : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 25 k = 0 ∧
    ({ consumentenkoop := false } : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 25 k = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **"Herstel het uiterlijk morgen" is te kort voor verzuim volgens art. 6:82, maar als aanmaning goed genoeg voor een andere reparateur**, als de verkoper daarna een redelijke tijd niets doet. Vóór die tijd om is, kan het nog niet. -/
theorem art7_21_lid6_geenTermijnNodig (k : Nat) : let b : Bezorging := ⟨some 10, 10, false, none⟩
    (Ingebrekestelling.aanmaning .schriftelijk b 11 false).verzuimVanaf = none ∧ ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 200 k = k ∧ ({} : Koopgebrek).verhaalHerstel .schriftelijk b 14 none 12 k = 0 := ⟨rfl, rfl, rfl⟩

/-! ## Ontbinden of minder betalen (art. 7:22) -/

/-- Hoe het herstel of de vervanging verliep (art. 7:22 lid 2 en 5). -/
@[artikel "7:22" 2, artikel "7:22" 5]
structure Herstelverloop where
  /-- Lid 2: de verkoper schoot tekort in art. 7:21 lid 3: te laat of met ernstige overlast. -/
  tekortInLid3 : Bool := false
  /-- Lid 5 a: niet (volgens art. 7:21 lid 7 en 8) voltooid. -/
  nietVoltooid : Bool := false
  /-- Lid 5 a: geweigerd de zaak in orde te maken. -/
  geweigerd : Bool := false
  /-- Lid 5 b: na een poging is de zaak nog steeds niet goed. -/
  mislukt : Bool := false
  /-- Lid 5 c: zo ernstig dat meteen ontbinden of verminderen gerechtvaardigd is. -/
  zeerErnstig : Bool := false
  /-- Lid 5 d: de verkoper zei, of het is duidelijk, dat het niet op tijd of niet zonder ernstige overlast zal lukken. -/
  zalNietLukken : Bool := false
  deriving DecidableEq, Repr

namespace Koopgebrek

/-- Art. 7:22 lid 2 en 5: is de tweede trap bereikt? Als herstel en vervanging allebei niet kunnen, of door wat de verkoper deed of naliet. Leeskeuze: het geleverde moet zelf niet aan de overeenkomst beantwoorden (lid 1). Beperkt alleen een recht van een derde het gebruik, dan verwijst art. 7:20 lid 2
naar art. 7:21 lid 1 en niet naar dit artikel; ontbinden kan dan volgens art. 6:265 (lid 4). Mist de zaak daardoor ook "de eigenschappen … die voor een normaal gebruik daarvan nodig zijn" (art. 7:17 lid 2), dan is `beroep` waar en geldt dit artikel wel. Andere lezing: art. 9 van Richtlijn (EU) 2019/771 geeft de consument ook dan prijsvermindering en ontbinding, tenzij het nationale recht al in nietigheid of ontbinding voorziet. -/
@[artikel "7:22" 2, artikel "7:22" 5]
def tweedeTrap (g : Koopgebrek) (v : Herstelverloop) : Bool :=
  g.consumentenkoop && g.beroep && ((!g.magHerstel && !g.magVervanging) || v.tekortInLid3 || v.nietVoltooid || v.geweigerd || v.mislukt || v.zeerErnstig || v.zalNietLukken)

/-- Art. 7:22 lid 1 b: mag de koper de prijs verminderen? -/
@[artikel "7:22" 1, artikel "7:22" 2, artikel "7:22" 5]
def magVerminderen (g : Koopgebrek) (v : Herstelverloop) : Bool := g.tweedeTrap v

/-- Art. 7:22 lid 1 a: mag de koper ontbinden? Niet bij een afwijking van geringe betekenis. -/
@[artikel "7:22" 1, artikel "7:22" 2, artikel "7:22" 5]
def magOntbinden (g : Koopgebrek) (v : Herstelverloop) (geringeBetekenis : Bool) : Bool := g.tweedeTrap v && !geringeBetekenis

end Koopgebrek

/-- **De klant kan niet meteen zijn geld terugvragen; eerst mag de winkel het goedmaken.** Lukt dat niet, duurt het te lang, weigert de winkel of kan het niet, dan wel. Voor een klein gebrek krijgt hij dan korting, geen geld terug. -/
theorem art7_22_eerstHerstel : let g : Koopgebrek := {}
    g.magOntbinden {} false = false ∧ [Herstelverloop.mk true false false false false false, ⟨false, true, false, false, false, false⟩, ⟨false, false, true, false, false, false⟩, ⟨false, false, false, true, false, false⟩, ⟨false, false, false, false, true, false⟩, ⟨false, false, false, false, false, true⟩].map (g.magOntbinden · false) =
      [true, true, true, true, true, true] ∧ g.magOntbinden { mislukt := true } true = false ∧ g.magVerminderen { mislukt := true } = true ∧ { g with herstelOnmogelijk := true }.magVerminderen {} = false ∧ { g with herstelOnmogelijk := true, vervangingOnevenredig := true }.magVerminderen {} = true ∧
    { g with consumentenkoop := false }.magOntbinden { mislukt := true } false = false ∧ { g with beroep := false }.magOntbinden { mislukt := true } false = false := by decide

/-- **Staat alleen een recht van een ander in de weg en beantwoordt de zaak verder aan de overeenkomst, dan geeft deze titel herstel of vervanging, maar geen korting of ontbinding** (art. 7:20 lid 2 noemt alleen art. 7:21 lid 1). Is de zaak daardoor niet geschikt voor normaal gebruik, zoals een telefoon die
niet aan mag, dan beantwoordt zij zelf niet aan de overeenkomst (art. 7:17 lid 2) en kan het wel. -/
theorem art7_20_lid2_alleenHerstel (v : Herstelverloop) (x : Bool) : let g : Koopgebrek := { beroep := false, rechtVanDerde := true }
    g.magHerstel = true ∧ g.magOntbinden v x = false ∧ g.magVerminderen v = false ∧ { g with beroep := ({ normaalGebruik := false } : Geleverd).beroep }.magOntbinden { mislukt := true } false = true ∧ { g with beroep := ({ normaalGebruik := false } : Geleverd).beroep }.magVerminderen { mislukt := true } = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Te laat of met ernstige overlast herstellen is op zichzelf al genoeg voor de tweede trap** (lid 2, slot), ook als het herstel uiteindelijk lukt. Lid 5 noemt dat geval niet. -/
theorem art7_22_lid2_zelfstandig (g : Koopgebrek) (b o : Bool) (h : g.consumentenkoop = true) (hr : g.beroep = true) (hh : g.magHerstel = true) :
    g.tweedeTrap { tekortInLid3 := !art7_21_lid3_goed b o } = !(b && !o) := by simp [Koopgebrek.tweedeTrap, h, hr, hh, art7_21_lid3_goed]

/-- Art. 7:22 lid 1 b en 7:50ai lid 5: de prijs na vermindering, in verhouding tot de waarde. De som is die van art. 6:270: de waarde zonder gebrek geldt als het aantal delen, het waardeverlies als het deel dat wegvalt. -/
@[artikel "7:22" 1, artikel "7:22" 3, artikel "7:50ai" 5]
def verminderdePrijs (prijs waardeGeleverd waardeZonderGebrek : Nat) : Nat := ({ prijs := prijs, betaald := prijs, delen := waardeZonderGebrek, geleverd := waardeGeleverd } : Ruil).prijsNa (waardeZonderGebrek - waardeGeleverd)

/-- Art. 7:22 lid 3 met art. 6:267: wat de koper op dag `d` moet betalen als hij de prijs op deze wijze verminderde. Net als ontbinden gaat dat schriftelijk of door de rechter. -/
@[artikel "7:22" 3]
def Koopgebrek.prijsOp (g : Koopgebrek) (v : Herstelverloop) (wijze : Ontbindingswijze) (d : Dag) (prijs waardeGeleverd waardeZonderGebrek : Nat) : Nat :=
  if g.magVerminderen v && wijze.op.any (· ≤ d) then verminderdePrijs prijs waardeGeleverd waardeZonderGebrek else prijs

/-- **Is de bank door een vlek nog € 600 waard in plaats van € 800, dan gaat er een kwart van de prijs af, wat die prijs ook was.** Wie een koopje van € 400 had, betaalt € 300. Bellen is niet genoeg. -/
theorem art7_22_vlek (p : Nat) (b : Bezorging) : verminderdePrijs 40000 60000 80000 = 30000 ∧ verminderdePrijs p 0 80000 = 0 ∧ ({} : Koopgebrek).prijsOp { mislukt := true } (.verklaring .schriftelijk ⟨some 5, 5, false, none⟩) 5 40000 60000 80000 = 30000 ∧
    ({} : Koopgebrek).prijsOp { mislukt := true } (.verklaring .schriftelijk ⟨some 5, 5, false, none⟩) 4 40000 60000 80000 = 40000 ∧ ({} : Koopgebrek).prijsOp { mislukt := true } (.verklaring .mondeling b) 9 p 60000 80000 = p ∧ ({} : Koopgebrek).prijsOp {} (.uitspraak 1) 9 p 60000 80000 = p := by
  refine ⟨by decide, ?_, by decide, by decide, rfl, rfl⟩
  simp [verminderdePrijs, Ruil.prijsNa]

/-- Een zaak uit een bestelling (art. 7:22 lid 6). -/
@[artikel "7:22" 6]
structure Bestelregel where
  /-- Wat de koper voor deze zaak heeft betaald. Dat kan minder zijn dan de prijs, zoals bij een aanbetaling. -/
  betaald : Nat
  gebrekkig : Bool := false
  /-- Van de koper is niet te verwachten dat hij deze goede zaak houdt zonder de gebrekkige. -/
  hoortErbij : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:22 lid 6: voor welke zaken kan worden ontbonden? Alleen de gebrekkige en wat daar redelijkerwijs bij hoort. -/
@[artikel "7:22" 6]
def art7_22_lid6_ontbindbaar (bestelling : List Bestelregel) : List Bestelregel := if bestelling.any (·.gebrekkig) then bestelling.filter fun b => b.gebrekkig || b.hoortErbij else []

/-- Art. 7:22 lid 7: wat de verkoper terugbetaalt en vanaf wanneer: "de voor de zaak betaalde prijs", bij ontvangst van de zaak of van het bewijs van verzending. Het terugzenden is op zijn kosten. -/
@[artikel "7:22" 7]
def art7_22_lid7_terug (bestelling : List Bestelregel) (verzendkosten : Nat) (zaakOntvangen bewijsOntvangen : Option Dag) : Nat × Option Dag :=
  (((art7_22_lid6_ontbindbaar bestelling).map (·.betaald)).sum + verzendkosten, eerste zaakOntvangen bewijsOntvangen)

/-- **Eén kapotte stoel uit een set van vier: de hele set mag terug, het tapijt uit dezelfde bestelling niet.** De winkel betaalt het terugsturen en moet betalen zodra hij het verzendbewijs heeft. Was er voor de stoel van € 100 pas € 50 aanbetaald, dan krijgt de klant € 50 terug. -/
theorem art7_22_lid6_stoelen : let set : List Bestelregel := [⟨10000, true, false⟩, ⟨10000, false, true⟩, ⟨10000, false, true⟩, ⟨10000, false, true⟩, ⟨50000, false, false⟩]
    art7_22_lid7_terug set 2500 none (some 12) = (42500, some 12) ∧ art7_22_lid7_terug set 2500 (some 14) (some 12) = (42500, some 12) ∧ art7_22_lid7_terug set 0 none none = (40000, none) ∧ art7_22_lid6_ontbindbaar [⟨10000, false, true⟩] = [] ∧ art7_22_lid7_terug [{ betaald := 5000, gebrekkig := true }] 0 (some 14) none = (5000, some 14) := by decide

/-- **Art. 7:22 lid 6 verwijst voor de grond voor ontbinding naar art. 7:21, maar dat artikel geeft er geen.** Herstel en vervanging bestaan daar zonder dat ontbinden mag; de gronden staan in art. 7:22 zelf. In Richtlijn (EU) 2019/771 wijst art. 16 lid 2 naar art. 13, dat hier over art. 7:21 en 7:22 is verdeeld. -/
@[verkeerdeVerwijzing in "7:22" lid 6, staat "7:21", bedoeld "7:22" lid 1 en "7:22" lid 5]
theorem art7_22_lid6_geenGrond21 : ({} : Koopgebrek).magHerstel = true ∧ ({} : Koopgebrek).magVervanging = true ∧ ({} : Koopgebrek).magOntbinden {} false = false := by decide

/-- **Weigert de verkoper, dan kan de klant meteen ontbinden of korting nemen, ook als de verkoper een goede reden had.** Art. 7:22 lid 5 onder a: "de verkoper heeft geweigerd de zaak aan de overeenkomst te laten beantwoorden overeenkomstig artikel 21 lid 3", dus binnen een redelijke termijn en zonder ernstige
overlast. Weigeren mag hij bij onevenredige kosten (art. 7:21 lid 4 en 5); de tweede trap is dan toch bereikt. -/
theorem art7_22_lid5_weigeren (o : Bool) : ({ herstelOnevenredig := true, vervangingOnevenredig := true } : Koopgebrek).magHerstel = false ∧ ({ herstelOnevenredig := true, vervangingOnevenredig := true } : Koopgebrek).magVervanging = false ∧
    ({ herstelOnevenredig := o, vervangingOnevenredig := o } : Koopgebrek).magVerminderen { geweigerd := true } = true := by cases o <;> decide

/-- Art. 7:22 lid 4: welke rechten de consument heeft: die van art. 7:20–7:22 en daarnaast alle andere, zoals schadevergoeding (art. 7:24) of ontbinding volgens art. 6:265. -/
@[artikel "7:22" 4]
def art7_22_lid4_rechten {α : Type} (koop andere : List α) : List α := koop ++ andere

/-- **De winkel kan een klant niet voorhouden dat hij door reparatie te vragen zijn schadevergoeding verspeelt.** -/
theorem art7_22_lid4_naast {α : Type} (k a : List α) (x : α) (h : x ∈ a) : x ∈ art7_22_lid4_rechten k a := List.mem_append_right k h

/-! ## Op tijd klagen en verjaring (art. 7:23) -/

/-- Een klacht over het geleverde (art. 7:23 lid 1). -/
@[artikel "7:23" 1]
structure Koopklacht where
  consumentenkoop : Bool := true
  ontdekt : Dag
  /-- De dag waarop de koper het gebrek redelijkerwijs had behoren te ontdekken. -/
  hadOntdekt : Option Dag := none
  /-- De zaak mist een eigenschap die zij volgens de verkoper had, of hij verzweeg feiten die hij kende of behoorde te kennen. -/
  toegezegdOfVerzwegen : Bool := false
  /-- Hoeveel dagen hier nog "bekwame tijd" zijn (oordeel). -/
  bekwameDagen : Nat
  /-- De dag waarop de koper het de verkoper meldde. -/
  gemeld : Option Dag
  deriving DecidableEq, Repr

/-- Een tijd waarin de koper zijn rechten niet kon uitoefenen door opzet van de verkoper (art. 7:23 lid 3), met de eerste en de laatste dag. -/
@[artikel "7:23" 3]
structure Opzettijd where
  van : Dag
  totEnMet : Dag
  deriving DecidableEq, Repr

/-- Art. 7:23 lid 3: het einde van een termijn die na dag `na` begon, als zij in deze tijden niet liep: elke dag daarvan die in de termijn valt, komt erbij. De tijden staan op volgorde en overlappen niet. -/
@[artikel "7:23" 3]
def eindeMetOpzet (na einde : Dag) : List Opzettijd → Dag
  | [] => einde
  | o :: rest => eindeMetOpzet na (if o.van ≤ einde then einde + (o.totEnMet + 1 - max o.van (na + 1)) else einde) rest

namespace Koopklacht

/-- Art. 7:23 lid 1: vanaf wanneer de bekwame tijd loopt. Bij consumentenkoop en bij een toezegging of verzwijging pas vanaf de ontdekking zelf. -/
@[artikel "7:23" 1]
def vanaf (k : Koopklacht) : Dag := if k.consumentenkoop || k.toegezegdOfVerzwegen then k.ontdekt else k.hadOntdekt.elim k.ontdekt (min k.ontdekt)

/-- Art. 7:23 lid 1: is op tijd geklaagd? Een consument is binnen twee maanden na de ontdekking altijd op tijd. -/
@[artikel "7:23" 1]
def tijdig (k : Koopklacht) : Bool := k.gemeld.any fun m => decide (m ≤ k.vanaf + k.bekwameDagen) || (k.consumentenkoop && decide (m ≤ maandenLater k.ontdekt 2))

/-- Art. 7:23 lid 2 en 3: de laatste dag om een vordering in te stellen: twee jaar na de melding, zonder de dagen waarop de koper door opzet van de verkoper zijn rechten niet kon uitoefenen. Een stuiting op tijd geeft een nieuwe termijn (art. 3:319), en ook die loopt op zulke dagen niet. -/
@[artikel "7:23" 2, artikel "7:23" 3]
def vorderenTot (k : Koopklacht) (opzet : List Opzettijd := []) (stuitingen : List Stuiting := []) : Option Dag :=
  if k.tijdig then k.gemeld.bind fun m => stuitingen.foldl (fun einde s => einde.bind fun e => if e < s.op then some e else (verjaringMet s.op 2 [s]).map fun nieuw => match s.gevolg with
      | .nieuweTermijn v => max e (eindeMetOpzet v nieuw opzet)
      | _ => e)
    (some (eindeMetOpzet m ({ feit := m, jaren := 2 } : Verjaringstermijn).laatsteDag opzet)) else none

/-- Art. 7:23 lid 1 en 2: kan de koper op dag `d` nog iets met het gebrek? Als verweer tegen een vordering tot betaling blijft vermindering of schadevergoeding altijd mogelijk, mits op tijd is geklaagd. -/
@[artikel "7:23" 1, artikel "7:23" 2]
def nogMogelijk (k : Koopklacht) (d : Dag) (alsVerweerTegenPrijs : Bool) (opzet : List Opzettijd := []) (stuitingen : List Stuiting := []) : Bool :=
  k.tijdig && (alsVerweerTegenPrijs || !isVerjaard (k.vorderenTot opzet stuitingen) d)

end Koopklacht

/-- **Meld een gebrek binnen twee maanden, dan zit een consument altijd goed.** Ontdekt op 2 maart 2026: tot en met 2 mei. Een bedrijf dat de partij niet inspecteerde, is al te laat als het gebrek eerder te zien was, tenzij de verkoper het verzweeg. -/
theorem art7_23_tweeMaanden : let o := Datum.nr ⟨2026, 3, 2⟩; let k (m : Datum) : Koopklacht := { ontdekt := o, hadOntdekt := some (o - 60), bekwameDagen := 14, gemeld := some m.nr }
    (k ⟨2026, 5, 2⟩).tijdig = true ∧ (k ⟨2026, 5, 3⟩).tijdig = false ∧ { k ⟨2026, 3, 3⟩ with consumentenkoop := false }.tijdig = false ∧ { k ⟨2026, 3, 3⟩ with consumentenkoop := false, toegezegdOfVerzwegen := true }.tijdig = true ∧
    { k ⟨2026, 3, 16⟩ with consumentenkoop := false, hadOntdekt := none }.tijdig = true ∧ { k ⟨2026, 3, 17⟩ with consumentenkoop := false, hadOntdekt := none }.tijdig = false ∧ { k ⟨2026, 3, 2⟩ with gemeld := none }.tijdig = false ∧
    { k ⟨2026, 5, 20⟩ with bekwameDagen := 90 }.tijdig = true := by decide +kernel

/-- **Wie op tijd klaagde, heeft daarna twee jaar om naar de rechter te gaan, en een aanmaning geeft weer twee jaar.** Daarna kan hij het gebrek nog gebruiken om niet alles te betalen. Wie te laat klaagde, kan ook dat niet. -/
theorem art7_23_lid2_tweeJaar : let m := Datum.nr ⟨2026, 3, 2⟩; let k : Koopklacht := { ontdekt := m, bekwameDagen := 14, gemeld := some m }
    k.vorderenTot = some (Datum.nr ⟨2028, 3, 2⟩) ∧ k.nogMogelijk (Datum.nr ⟨2028, 3, 2⟩) false = true ∧ k.nogMogelijk (Datum.nr ⟨2028, 3, 3⟩) false = false ∧ k.nogMogelijk (Datum.nr ⟨2040, 1, 1⟩) true = true ∧
    k.vorderenTot [] [⟨Datum.nr ⟨2027, 6, 1⟩, .nieuweTermijn (Datum.nr ⟨2027, 6, 1⟩)⟩] = some (Datum.nr ⟨2029, 6, 1⟩) ∧ { k with gemeld := none }.nogMogelijk m true = false := by decide +kernel

/-- **Houdt de verkoper de klant tien dagen met opzet aan het lijntje, dan krijgt die tien dagen extra, ook in de termijn na een aanmaning.** Gemeld op 2 maart 2026: tot en met 12 maart 2028. Aangemaand op 1 juni 2027 en daarna tien dagen opzet: tot en met 11 juni 2029. Tien dagen van vóór die aanmaning
tellen alleen voor de oude termijn. Dagen van vóór de melding of na het einde van de termijn tellen niet. -/
theorem art7_23_lid3_opzet : let m := Datum.nr ⟨2026, 3, 2⟩; let k : Koopklacht := { ontdekt := m, bekwameDagen := 14, gemeld := some m }; let tien (g : Datum) : Opzettijd := ⟨g.nr, g.nr + 9⟩; let s := Datum.nr ⟨2027, 6, 1⟩; let stuiting : Stuiting := ⟨s, .nieuweTermijn s⟩
    k.vorderenTot [tien ⟨2026, 3, 10⟩] = some (Datum.nr ⟨2028, 3, 12⟩) ∧ k.vorderenTot [tien ⟨2027, 7, 1⟩] [stuiting] = some (Datum.nr ⟨2029, 6, 11⟩) ∧ k.vorderenTot [tien ⟨2026, 3, 10⟩] [stuiting] = some (Datum.nr ⟨2029, 6, 1⟩) ∧ k.vorderenTot [tien ⟨2026, 3, 10⟩, tien ⟨2028, 3, 12⟩] = some (Datum.nr ⟨2028, 3, 22⟩) ∧
    k.vorderenTot [tien ⟨2026, 2, 1⟩] = some (Datum.nr ⟨2028, 3, 2⟩) ∧ k.vorderenTot [tien ⟨2026, 2, 25⟩] = some (Datum.nr ⟨2028, 3, 6⟩) ∧ k.vorderenTot [tien ⟨2028, 3, 3⟩] = some (Datum.nr ⟨2028, 3, 2⟩) ∧ k.vorderenTot [] [⟨Datum.nr ⟨2028, 3, 3⟩, .nieuweTermijn (Datum.nr ⟨2028, 3, 3⟩)⟩] = some (Datum.nr ⟨2028, 3, 2⟩) ∧
    k.nogMogelijk (Datum.nr ⟨2028, 3, 12⟩) false [tien ⟨2026, 3, 10⟩] = true ∧ k.nogMogelijk (Datum.nr ⟨2028, 3, 13⟩) false [tien ⟨2026, 3, 10⟩] = false ∧ k.nogMogelijk (Datum.nr ⟨2029, 6, 1⟩) false [] [stuiting] = true ∧
    k.vorderenTot [] [⟨Datum.nr ⟨2028, 3, 2⟩, .nieuweTermijn (Datum.nr ⟨2028, 3, 2⟩)⟩] = some (Datum.nr ⟨2030, 3, 2⟩) ∧ k.vorderenTot [] [⟨s, .geen⟩] = some (Datum.nr ⟨2028, 3, 2⟩) ∧ k.vorderenTot [] [⟨s, .geenTermijn⟩] = none := by decide +kernel

/-! ## Schadevergoeding en verhaal op de voorschakel (art. 7:24 en 7:25) -/

/-- Een schadepost bij een gebrekkige zaak (art. 7:24 lid 2). -/
@[artikel "7:24" 2]
structure Koopschade where
  bedrag : Nat
  /-- De schade komt door een veiligheidsgebrek waarvoor de producent aansprakelijk kan zijn (art. 6:185 en 6:190). -/
  product : Option Productschade := none
  deriving DecidableEq, Repr

/-- Valt de post onder de productaansprakelijkheid? De koper is een natuurlijk persoon. -/
@[artikel "7:24" 2]
def Koopschade.voorProducent (s : Koopschade) : Bool := s.product.any (·.vergoed true)

/-- Art. 7:24 lid 1 en 2: de schadevergoeding die de verkoper bij een consumentenkoop moet betalen. Schade waarvoor de producent instaat, alleen als de verkoper het gebrek kende of behoorde te kennen, of beloofde dat het er niet was. -/
@[artikel "7:24" 1, artikel "7:24" 2]
def art7_24_vergoeding (oorzaak : Oorzaak) (posten : List Koopschade) (kendeOfBehoordeTeKennen afwezigheidToegezegd : Bool) (eigenSchuld : EigenSchuld := {}) : Nat :=
  let telt := posten.filter fun s => !s.voorProducent || kendeOfBehoordeTeKennen || afwezigheidToegezegd
  if oorzaak.toerekenbaar then ({ schade := (telt.map (·.bedrag)).sum, eigenSchuld := eigenSchuld } : Schadebegroting).vergoeding else 0

/-- Art. 7:24 lid 3: welke posten geven de verkoper, na betaling, recht op overdracht van de rechten tegen de producent? -/
@[artikel "7:24" 3]
def art7_24_lid3_overTeDragen (posten : List Koopschade) (kendeOfBehoordeTeKennen afwezigheidToegezegd : Bool) : List Koopschade := if kendeOfBehoordeTeKennen || afwezigheidToegezegd then posten.filter (·.voorProducent) else []

/-- **Een ontplofte accu: voor de verbrande hand en bank moet je bij de fabrikant zijn, voor de huurtelefoon bij de winkel.** Wist de winkel van het gevaar, dan betaalt die alles en kan hij het bij de fabrikant halen. Zonder toerekening betaalt de winkel niets. -/
theorem art7_24_accu : let posten : List Koopschade := [⟨300000, some .persoon⟩, ⟨80000, some (.zaak false false false)⟩, ⟨5000, none⟩, ⟨40000, some (.zaak true false false)⟩]
    art7_24_vergoeding { krachtensVerkeersopvatting := true } posten false false = 45000 ∧ art7_24_vergoeding { krachtensVerkeersopvatting := true } posten true false = 425000 ∧ art7_24_vergoeding { krachtensVerkeersopvatting := true } posten false true = 425000 ∧ art7_24_vergoeding {} posten true true = 0 ∧
    (art7_24_lid3_overTeDragen posten true false).map (·.bedrag) = [300000, 80000] ∧ (art7_24_lid3_overTeDragen posten false true).map (·.bedrag) = [300000, 80000] ∧ art7_24_lid3_overTeDragen posten false false = [] := by decide

/-- De verkoper die schade verhaalt op degene van wie hij kocht (art. 7:25). -/
@[artikel "7:25" 1, artikel "7:25" 3, artikel "7:25" 4, artikel "7:25" 5, artikel "7:25" 6]
structure Ketenverhaal where
  /-- Lid 1: de koper heeft bij een tekortkoming als in art. 7:24 rechten tegen de verkoper uitgeoefend. -/
  koperOefendeUit : Bool := true
  /-- Lid 1: ook de voorschakel handelde bij de verkoop in beroep of bedrijf. -/
  voorschakelInBedrijf : Bool := true
  /-- Wat de verkoper aan de koper kwijt was, zonder kosten van verweer. -/
  schade : Nat
  /-- Lid 6: het deel daarvan dat productschade is. -/
  productschade : Nat := 0
  verweerkosten : Nat := 0
  redelijkeVerweerkosten : Nat := 0
  /-- Lid 3: de verkoper kende de feiten of behoorde die te kennen. -/
  verkoperKende : Bool := false
  /-- Lid 3: de oorzaak ligt na de aflevering aan de verkoper. -/
  oorzaakBijVerkoper : Bool := false
  /-- Lid 4: het bedrag zonder een toezegging die de verkoper zelf deed; `none`: die was er niet. -/
  zonderToezegging : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:25 lid 1, 3, 4 en 6: wat de voorschakel moet vergoeden. Volgens lid 5 geldt hetzelfde voor elke eerdere schakel. -/
@[artikel "7:25" 1, artikel "7:25" 3, artikel "7:25" 4, artikel "7:25" 5, artikel "7:25" 6]
def Ketenverhaal.bedrag (k : Ketenverhaal) : Nat :=
  if k.koperOefendeUit && k.voorschakelInBedrijf && !k.verkoperKende && !k.oorzaakBijVerkoper then
    let totaal := k.schade - k.productschade + min k.verweerkosten k.redelijkeVerweerkosten
    k.zonderToezegging.elim totaal (min totaal)
  else 0

/-- Art. 7:25 lid 2: het gevolg van een beding dat het verhaal ten nadele van de verkoper beperkt. -/
@[artikel "7:25" 2]
def art7_25_lid2_beding (tenNadeleVerkoper : Bool) : Geldigheid := halfdwingend tenNadeleVerkoper false

/-- **De fietsenwinkel haalt zijn schade bij de importeur, tenzij hij het gebrek kende of zelf veroorzaakte.** Beloofde de winkel te veel, dan blijft dat voor hem. Van onnodige advocaatkosten krijgt hij niets terug, en de importeur kan het verhaal niet uitsluiten. -/
theorem art7_25_fietsenwinkel : let k : Ketenverhaal := { schade := 50000 }
    k.bedrag = 50000 ∧ { k with verweerkosten := 30000, redelijkeVerweerkosten := 10000 }.bedrag = 60000 ∧ { k with verkoperKende := true }.bedrag = 0 ∧ { k with oorzaakBijVerkoper := true }.bedrag = 0 ∧ { k with zonderToezegging := some 20000 }.bedrag = 20000 ∧ { k with zonderToezegging := some 90000 }.bedrag = 50000 ∧
    { k with productschade := 15000 }.bedrag = 35000 ∧ { k with voorschakelInBedrijf := false }.bedrag = 0 ∧ { k with koperOefendeUit := false }.bedrag = 0 ∧ art7_25_lid2_beding true = .vernietigbaar ∧ art7_25_lid2_beding false = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
