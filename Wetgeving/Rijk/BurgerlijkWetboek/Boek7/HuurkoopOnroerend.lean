import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Goederenkrediet
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopWoning
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Woningkrediet

/-!
# Burgerlijk Wetboek Boek 7, titel 2B, afdeling 2: huurkoop van onroerende zaken en van woonruimte (art. 7:101–7:117)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bij huurkoop van een huis betaalt de koper in termijnen en krijgt hij de eigendom pas later. De inschrijving beschermt hem zoals die van een koop (art. 7:3). Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Wat huurkoop van een onroerende zaak is (art. 7:101 en 7:113) -/

/-- Art. 7:101 lid 1 en 2: een onroerende zaak, of een recht waaraan zij is onderworpen. -/
@[artikel "7:101" 1, artikel "7:101" 2]
def Goed.onroerendOfRechtDaarop : Goed → Bool
  | .zaak o _ => art3_3_onroerend o
  | .beperktRecht _ g => g.onroerendOfRechtDaarop
  | _ => false

/-- Een overeenkomst van huurkoop van een onroerende zaak. -/
@[artikel "7:101" 1, artikel "7:101" 2, artikel "7:113" 1, artikel "7:113" 2]
structure Onroerendehuurkoop where
  goed : Goed := voorbeeldGrond
  koper : Partij := ⟨true, false⟩
  /-- Lid 1: een koop in termijnen, of een samenstel van overeenkomsten dat een commerciële eenheid vormt. -/
  samenstel : Option Aankoopfinanciering := none
  afgeleverd : Dag
  /-- De dagen waarop de termijnen verschijnen die voor de eigendomsoverdracht moeten zijn voldaan. -/
  termijnen : List Dag
  /-- Art. 7:113 lid 1: tot bewoning bestemd, of een bestanddeel daarvan. -/
  woning : Bool := true
  /-- Art. 7:113 lid 2: gegeven als bedrijfsruimte met een afhankelijke woning. -/
  bedrijfsruimteMetWoning : Bool := false
  /-- Art. 7:113 lid 3: een andere overeenkomst met dezelfde strekking. -/
  zelfdeStrekking : Bool := false
  deriving DecidableEq, Repr

namespace Onroerendehuurkoop

/-- Art. 7:101 lid 1 en 2: is het huurkoop? De eigendom gaat pas over na ten minste twee termijnen die na de aflevering verschijnen. Art. 7:113 lid 3 stelt een overeenkomst "met dezelfde strekking" daarmee gelijk.
Leeskeuze: dat geldt voor de hele afdeling, ook voor een winkelpand, want lid 3 zegt "deze afdeling" en lid 1 en 2 "deze onderafdeling". Andere lezing: lid 3 staat in onderafdeling 2 en geldt alleen voor woonruimte. -/
@[artikel "7:101" 1, artikel "7:101" 2, artikel "7:113" 3]
def isHuurkoop (h : Onroerendehuurkoop) : Bool := h.goed.onroerendOfRechtDaarop && (h.zelfdeStrekking || (h.samenstel.all (·.commercieleEenheid) && decide (2 ≤ (h.termijnen.filter (h.afgeleverd < ·)).length)))

/-- Art. 7:101 lid 3: gelden de regels over huur en pacht? Niet bij huurkoop, ook niet als partijen het huur noemen. -/
@[artikel "7:101" 3]
def huurregelsGelden (h : Onroerendehuurkoop) (alsHuurGesloten : Bool) : Bool := alsHuurGesloten && !h.isHuurkoop

/-- Art. 7:113 lid 1 en 2: gelden de regels voor huurkoop van woonruimte? Voor een consument, niet bij een bedrijfsruimte met afhankelijke woning. -/
@[artikel "7:113" 1, artikel "7:113" 2]
def vanWoonruimte (h : Onroerendehuurkoop) : Bool := h.isHuurkoop && h.woning && h.koper.consument && !h.bedrijfsruimteMetWoning

/-- Art. 7:113 lid 4: welke onderafdelingen gelden: de algemene, en bij woonruimte de bijzondere, die voorgaat. -/
@[artikel "7:113" 4]
def onderafdelingen (h : Onroerendehuurkoop) (strijd : Bool) : List Nat := if h.vanWoonruimte then kredietVoorrang 2 1 strijd else if h.isHuurkoop then [1] else []

end Onroerendehuurkoop

/-- Huurkoop van een huis: geleverd op dag 100, met termijnen op dag 130 en 160. -/
def voorbeeldHuurkoop : Onroerendehuurkoop := { afgeleverd := 100, termijnen := [130, 160] }

/-- **Wie een huis in termijnen koopt en er vast in gaat wonen, heeft huurkoop, geen huur.** Is er na de levering nog maar één termijn, dan is het gewone koop. Ook een recht van erfpacht kan in huurkoop worden gegeven. -/
theorem art7_101_termijnen : let h := voorbeeldHuurkoop
    h.isHuurkoop = true ∧ h.huurregelsGelden true = false ∧ { h with termijnen := [130] }.isHuurkoop = false ∧ { h with termijnen := [130] }.huurregelsGelden true = true ∧ { h with termijnen := [100, 130] }.isHuurkoop = false ∧ { h with goed := voorbeeldFiets }.isHuurkoop = false ∧
    { h with goed := .beperktRecht .erfpacht voorbeeldGrond }.isHuurkoop = true ∧ { h with samenstel := some {} }.isHuurkoop = false ∧ { h with samenstel := some { viaLeverancier := true } }.isHuurkoop = true := by decide

/-- **De extra bescherming is er alleen voor een particulier die er gaat wonen.** Een winkel met een bovenwoning valt erbuiten. Een constructie met dezelfde strekking valt er wel onder, ook met maar één termijn. -/
theorem art7_113_winkel : let h := voorbeeldHuurkoop
    h.vanWoonruimte = true ∧ { h with koper := ⟨true, true⟩ }.vanWoonruimte = false ∧ { h with bedrijfsruimteMetWoning := true }.vanWoonruimte = false ∧ { h with woning := false }.vanWoonruimte = false ∧ { h with termijnen := [130], zelfdeStrekking := true }.vanWoonruimte = true ∧ { h with termijnen := [130] }.vanWoonruimte = false ∧
    { h with goed := voorbeeldFiets, zelfdeStrekking := true }.vanWoonruimte = false ∧ h.onderafdelingen true = [2] ∧ h.onderafdelingen false = [2, 1] ∧ { h with woning := false }.onderafdelingen true = [1] ∧ { h with termijnen := [] }.onderafdelingen false = [] := by decide

/-! ## De akte en het register (art. 7:102–7:104 en 7:114) -/

/-- Een notariële akte van huurkoop (art. 7:102 lid 2 en 7:114 lid 4). De letters zijn die van art. 7:114 lid 4: a koopprijs, b aflossing en rente per termijn, c kosten voor de huurkoper, d betaaltijdstippen, e voorbehoud en overgang van de eigendom, f gevolgen van vervroegd aflossen, g getaxeerde waarde, h hypotheken en andere beperkte rechten. -/
@[artikel "7:102" 1, artikel "7:102" 2, artikel "7:114" 4]
structure Huurkoopakte where
  notarieel : Bool := true
  vermeldt : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h']
  deriving DecidableEq, Repr

/-- Art. 7:102 lid 2 en 7:114 lid 4: staat alles erin? Bij woonruimte acht onderdelen, anders vier. -/
@[artikel "7:102" 2, artikel "7:114" 4]
def Huurkoopakte.volledig (a : Huurkoopakte) (woonruimte : Bool) : Bool := a.notarieel && (if woonruimte then ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'] else ['a', 'b', 'd', 'e']).all a.vermeldt.contains

/-- Art. 7:102 lid 1 en 7:114 lid 2: kan een partij van de ander eisen dat hij aan de akte meewerkt? Zolang die er niet is. -/
@[artikel "7:102" 1, artikel "7:114" 2]
def Onroerendehuurkoop.medewerkingAkte (h : Onroerendehuurkoop) (akteOpgemaakt : Bool) : Bool := h.isHuurkoop && !akteOpgemaakt

/-- **Beide partijen kunnen de gang naar de notaris afdwingen**, en tot die tijd kan de koop zelf al worden ingeschreven (art. 7:3). Bij een winkelpand hoeft er geen taxatie in de akte, bij een woning wel. -/
theorem art7_102_notaris (d : Dag) : voorbeeldHuurkoop.medewerkingAkte false = true ∧ voorbeeldHuurkoop.medewerkingAkte true = false ∧ { voorbeeldHuurkoop with termijnen := [] }.medewerkingAkte false = false ∧ ({ goed := voorbeeldGrond } : Koopinschrijving).mogelijk d = true ∧
    ({ vermeldt := ['a', 'b', 'd', 'e'] } : Huurkoopakte).volledig false = true ∧ ({ vermeldt := ['a', 'b', 'd', 'e'] } : Huurkoopakte).volledig true = false ∧ ({} : Huurkoopakte).volledig true = true ∧ ({ notarieel := false } : Huurkoopakte).volledig false = false ∧
    ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'].all (fun c => !({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h'].erase c } : Huurkoopakte).volledig true) = true ∧ ['a', 'b', 'd', 'e'].all (fun c => !({ vermeldt := ['a', 'b', 'd', 'e'].erase c } : Huurkoopakte).volledig false) = true := by
  refine ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Ook bij een winkelpand moeten beide partijen aan de akte meewerken, en ook bij een constructie die alleen de strekking van huurkoop van een woning heeft. Een vordering is geen onroerende zaak. -/
theorem art7_102_winkelpand : { voorbeeldHuurkoop with woning := false }.medewerkingAkte false = true ∧ { voorbeeldHuurkoop with termijnen := [130], zelfdeStrekking := true }.medewerkingAkte false = true ∧ { voorbeeldHuurkoop with goed := .vordering .opNaam }.isHuurkoop = false := by decide

/-- Wat over een huurkoop kan worden ingeschreven (art. 7:102 lid 1 en 7:103). -/
@[artikel "7:102" 1, artikel "7:103" 1, artikel "7:103" 2]
inductive Huurkoopfeit where
  /-- Art. 7:102: de notariële akte. -/ | akte
  /-- Lid 1 onder a: een uitspraak die in de plaats van de akte treedt. -/ | vervangendeUitspraak (u : VervangendeUitspraak)
  /-- Lid 1 onder b: vernietiging, ontbinding of wijziging door een rechtshandeling; `ingeschreven`: de huurkoop staat zelf in het register. -/ | aantasting (ingeschreven : Bool)
  /-- Lid 1 onder b: hetzelfde door een uitspraak. -/ | aantastingDoorUitspraak (ingeschreven : Bool) (u : VervangendeUitspraak)
  /-- Lid 1 onder c: rechten of verplichtingen gaan op een ander over. -/ | overgang
  deriving DecidableEq, Repr

/-- Art. 7:103: kan het feit op dag `op` worden ingeschreven? Een uitspraak als zij is betekend en vaststaat, of uitvoerbaar bij voorraad is en de termijn van art. 3:301 lid 1 om is. -/
@[artikel "7:102" 1, artikel "7:103" 1, artikel "7:103" 2]
def Huurkoopfeit.inschrijfbaar (op : Dag) : Huurkoopfeit → Bool
  | .akte | .overgang => true
  | .vervangendeUitspraak u => u.inschrijfbaar op
  | .aantasting i => i
  | .aantastingDoorUitspraak i u => i && u.inschrijfbaar op

/-- **Weigert de verkoper te tekenen, dan kan het vonnis het register in.** Is hoger beroep nog mogelijk, dan pas veertien dagen na de betekening. Zonder deze bepalingen zou een huurkoop, als persoonlijk recht, niet in het register passen (art. 3:17 lid 2). -/
theorem art7_103_vonnis (op : Dag) (i : Bool) (u : VervangendeUitspraak) : let v : VervangendeUitspraak := { betekend := some (Datum.nr ⟨2026, 3, 2⟩), uitvoerbaarBijVoorraad := true }
    (Huurkoopfeit.vervangendeUitspraak v).inschrijfbaar (Datum.nr ⟨2026, 3, 16⟩) = false ∧ (Huurkoopfeit.vervangendeUitspraak v).inschrijfbaar (Datum.nr ⟨2026, 3, 17⟩) = true ∧ (Huurkoopfeit.vervangendeUitspraak { v with inKrachtVanGewijsde := true }).inschrijfbaar (Datum.nr ⟨2026, 3, 3⟩) = true ∧
    (Huurkoopfeit.aantasting i).inschrijfbaar op = i ∧ (Huurkoopfeit.aantastingDoorUitspraak false u).inschrijfbaar op = false ∧ (Huurkoopfeit.aantastingDoorUitspraak true u).inschrijfbaar op = u.inschrijfbaar op ∧
    InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false ∧ InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar (Huurkoopfeit.akte.inschrijfbaar op) = true ∧ Huurkoopfeit.overgang.inschrijfbaar op = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, by simp [Huurkoopfeit.inschrijfbaar], rfl, rfl, rfl⟩

/-- Art. 7:104 lid 1: kan het feit niet tegen de huurkoper worden ingeroepen, omdat de akte van huurkoop op dag `ingeschreven` in het register kwam? Als bij een gewone koop (art. 7:3 lid 3), maar een ouder recht op levering van een ander telt alleen als daarvoor al beslag was ingeschreven; dat de huurkoper het kende, maakt niet uit. -/
@[artikel "7:104" 1]
def LaterFeit.huurkoperBeschermd (f : LaterFeit) (ingeschreven : Dag) (eigen : Leveringsrecht) : Bool := match f with
  | .vervreemding v | .vervolg v => decide (ingeschreven < v.op) && !v.uitEerderIngeschrevenKoop && !v.beslagTotLevering
  | f => f.afgeweerd ingeschreven eigen

/-- **Gaat de verkoper failliet, dan houdt de huurkoper zijn huis, ook als hij pas over tien jaar eigenaar wordt.** Bij een gewone koop is dat na zes maanden zonder levering voorbij (art. 7:3 lid 4). En anders dan een gewone koper wint de huurkoper ook als hij wist dat het huis al aan een ander was verkocht. -/
theorem art7_104_failliet (i d : Dag) (e : Leveringsrecht) (h : i < d) : (LaterFeit.insolventie d).huurkoperBeschermd i e = true ∧ (LaterFeit.insolventie i).huurkoperBeschermd i e = false ∧ (LaterFeit.beslag d).huurkoperBeschermd i e = true ∧ (LaterFeit.verhuur d).huurkoperBeschermd i e = true ∧
    (LaterFeit.insolventie 30).koperBeschermd 20 { schuldeiser := "koper", ontstaan := 10 } none 4000 = false ∧
    (let bekend : AndereVervreemding := { op := 30, leveringsrecht := { schuldeiser := "eerste koper", ontstaan := 5 }, koperKende := true }
     (LaterFeit.vervreemding bekend).huurkoperBeschermd 20 { schuldeiser := "huurkoper", ontstaan := 10 } = true ∧ (LaterFeit.vervreemding bekend).afgeweerd 20 { schuldeiser := "huurkoper", ontstaan := 10 } = false ∧ (LaterFeit.vervreemding { bekend with beslagTotLevering := true }).huurkoperBeschermd 20 { schuldeiser := "huurkoper", ontstaan := 10 } = false ∧
     (LaterFeit.vervolg { bekend with uitEerderIngeschrevenKoop := true }).huurkoperBeschermd 20 { schuldeiser := "huurkoper", ontstaan := 10 } = false ∧ (LaterFeit.vervreemding { bekend with op := 20 }).huurkoperBeschermd 20 { schuldeiser := "huurkoper", ontstaan := 10 } = false) := by
  refine ⟨by simp [LaterFeit.huurkoperBeschermd, LaterFeit.afgeweerd, h], by simp [LaterFeit.huurkoperBeschermd, LaterFeit.afgeweerd], by simp [LaterFeit.huurkoperBeschermd, LaterFeit.afgeweerd, h], by simp [LaterFeit.huurkoperBeschermd, LaterFeit.afgeweerd, h], by decide +kernel, by decide⟩

/-- Art. 7:104 lid 2: was de huurkoop eerst als gewone koop ingeschreven (art. 7:3), dan telt de inschrijving van de akte van huurkoop als levering. Blijft de eerste inschrijving op dag `d` werken? -/
@[artikel "7:104" 2]
def art7_104_lid2_blijftWerken (koopIngeschreven : Dag) (akteIngeschreven : Option Dag) (d : Dag) : Bool := art7_3_lid4_werkt koopIngeschreven akteIngeschreven d

/-- **Komt de notariële akte binnen zes maanden in het register, dan houdt de koper zijn oude plek.** Eén dag later is de eerste inschrijving alsof zij er nooit was. -/
theorem art7_104_lid2_zesMaanden : let i := Datum.nr ⟨2026, 3, 2⟩; let na := Datum.nr ⟨2028, 1, 1⟩
    art7_104_lid2_blijftWerken i (some (Datum.nr ⟨2026, 9, 2⟩)) na = true ∧ art7_104_lid2_blijftWerken i (some (Datum.nr ⟨2026, 9, 3⟩)) na = false ∧ art7_104_lid2_blijftWerken i none na = false := by decide +kernel

/-- Art. 7:104 lid 3 met art. 3:24: is de huurkoper beschermd tegen een feit dat niet in het register stond? Zijn inschrijving telt als een verkrijging van een registergoed. -/
@[artikel "7:104" 3]
def huurkoperVertrouwtRegister (akteIngeschreven : Bool) (f : VerzwegenFeit) (kende : Bool) : Bool := !art3_24_tegenwerpbaar f { bijzondereTitel := true, ingeschreven := akteIngeschreven, kende }

/-- Een verzwegen hypotheek raakt de ingeschreven huurkoper niet, tenzij hij haar kende. Staat zijn akte niet in het register, dan heeft hij die bescherming niet. -/
theorem art7_104_lid3_verzwegen (k : Bool) : huurkoperVertrouwtRegister true .anderInschrijfbaar false = true ∧ huurkoperVertrouwtRegister true .anderInschrijfbaar true = false ∧ huurkoperVertrouwtRegister false .anderInschrijfbaar k = false ∧ huurkoperVertrouwtRegister true .nietInschrijfbaar false = false := by cases k <;> decide

/-- Art. 7:104 lid 3 met art. 3:25 en 3:26: is de huurkoper beschermd tegen een feit dat verkeerd in het register stond? `authentiek`: het was in een authentieke akte vastgesteld (art. 3:25); `konZorgen`: wie zich op de fout beroept, had voor een juist register kunnen zorgen (art. 3:26). -/
@[artikel "7:104" 3]
def huurkoperVertrouwtInschrijving (akteIngeschreven authentiek konZorgen kende bleekUitRegister : Bool) : Bool :=
  !({ authentiekVastgesteld := authentiek, konZorgenVoorOvereenstemming := konZorgen, verkrijger := { bijzondereTitel := true, ingeschreven := akteIngeschreven, kende }, mogelijkheidBleekUitRegister := bleekUitRegister } : OnjuisteInschrijving).tegenwerpbaar

/-- **Staat de verkeerde als eigenaar in het register, dan mag de huurkoper daarop afgaan**, als de echte eigenaar dat had kunnen laten verbeteren of een notaris het had vastgesteld. Dat geldt niet als zijn akte niet is ingeschreven, als hij de fout kende of als zij uit het register bleek. -/
theorem art7_104_lid3_onjuist (a z : Bool) : huurkoperVertrouwtInschrijving true a z false false = (a || z) ∧ huurkoperVertrouwtInschrijving false a z false false = false ∧ huurkoperVertrouwtInschrijving true a z true false = false ∧ huurkoperVertrouwtInschrijving true a z false true = false := by
  cases a <;> cases z <;> decide

/-- Hoe huurkoop van woonruimte is gesloten (art. 7:114 lid 1 en 3). -/
@[artikel "7:114" 1, artikel "7:114" 3]
structure Woonhuurkoopsluiting where
  notarieleAkte : Bool := true
  /-- Lid 1: een volmacht is schriftelijk; `none`: er is geen volmacht. -/
  volmachtSchriftelijk : Option Bool := none
  /-- Lid 3: de laatste dag van de redelijke termijn die de verkoper stelde om mee te werken; `none`: niet gesteld. -/
  termijnGesteldTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:114 lid 1 en 3: is de overeenkomst op dag `d` door deze partij vernietigbaar? Zolang de akte ontbreekt; de verkoper pas als zijn termijn om is. -/
@[artikel "7:114" 1, artikel "7:114" 3]
def Woonhuurkoopsluiting.vernietigbaarDoor (s : Woonhuurkoopsluiting) (doorKoper : Bool) (d : Dag) : Bool := !s.notarieleAkte && (doorKoper || s.termijnGesteldTot.any (· < d))

/-- Art. 7:114 lid 1 met art. 3:39: een mondelinge volmacht is nietig. -/
@[artikel "7:114" 1]
def Woonhuurkoopsluiting.volmacht (s : Woonhuurkoopsluiting) : Geldigheid := ({ zijdigheid := .eenzijdigGericht, gebreken := if s.volmachtSchriftelijk.getD true then [] else [.vorm none] } : Rechtshandeling).geldigheid

/-- Art. 7:114 lid 3: wat de koper na vernietiging terugkrijgt: wat hij betaalde, min een vergoeding voor het gebruik. -/
@[artikel "7:114" 3]
def art7_114_lid3_terug (betaald gebruik : Nat) : Nat := betaald - gebruik

/-- **Zonder notaris kan de koper altijd terug, de verkoper pas na een laatste kans.** Bij een gewone woningkoop is een mondelinge afspraak nietig (art. 7:2), maar volstaat een onderhandse akte. -/
theorem art7_114_zonderNotaris (d : Dag) (k : Bool) : let s : Woonhuurkoopsluiting := { notarieleAkte := false }
    s.vernietigbaarDoor true d = true ∧ s.vernietigbaarDoor false d = false ∧ { s with termijnGesteldTot := some d }.vernietigbaarDoor false d = false ∧ { s with termijnGesteldTot := some d }.vernietigbaarDoor false (d + 1) = true ∧ ({} : Woonhuurkoopsluiting).vernietigbaarDoor k d = false ∧
    ({ volmachtSchriftelijk := some false } : Woonhuurkoopsluiting).volmacht = .nietig ∧ ({} : Woonhuurkoopsluiting).volmacht = .geldig ∧ art7_114_lid3_terug 3000000 1200000 = 1800000 ∧ ({} : Woningkoop).geldigheid true = .geldig := by
  refine ⟨by simp [Woonhuurkoopsluiting.vernietigbaarDoor], by simp [Woonhuurkoopsluiting.vernietigbaarDoor], by simp [Woonhuurkoopsluiting.vernietigbaarDoor], ?_, by simp [Woonhuurkoopsluiting.vernietigbaarDoor], by decide, by decide, by decide, by decide⟩
  simp [Woonhuurkoopsluiting.vernietigbaarDoor]

/-- De taxateur van de woonruimte (art. 7:114 lid 4 onder g en lid 5): samen gekozen, of anders door de kantonrechter op verzoek van een partij. -/
@[artikel "7:114" 4, artikel "7:114" 5]
def art7_114_taxateur (samen kantonrechter : Option String) : Option String := samen.or kantonrechter

/-- Wanneer de notaris de akte mag verlijden (art. 7:114 lid 5 en 6). -/
@[artikel "7:114" 5, artikel "7:114" 6]
structure Huurkoopverlijden where
  /-- De dag waarop partijen het taxatierapport kregen; `none`: er is er geen. -/
  taxatieOntvangen : Option Dag
  /-- Lid 5: het rapport bevat een beschrijving van de onderhoudstoestand van de woonruimte. -/
  onderhoudBeschreven : Bool := true
  /-- Lid 5: het bevat ook een beoordeling daarvan. -/
  onderhoudBeoordeeld : Bool := true
  /-- Wie het rapport maakte. -/
  opgemaaktDoor : String
  /-- Lid 4 onder g: de taxateur die partijen samen aanwezen; `none`: zij werden het niet eens. -/
  taxateurSamen : Option String := some opgemaaktDoor
  /-- Lid 5: de taxateur die de kantonrechter dan aanwees. -/
  taxateurKantonrechter : Option String := none
  /-- Aan art. 7:122 lid 1–5 is voldaan: de toegesneden informatie en het bindende aanbod. -/
  informatie : Woningkredietinformatie := {}
  aanbod : Woningkredietaanbod
  deriving DecidableEq, Repr

/-- Art. 7:114 lid 6: mag het op dag `d`? Partijen hadden ten minste veertien dagen voor "het in het vierde en vijfde lid bedoelde taxatierapport", dus een rapport van de taxateur die partijen samen of de kantonrechter aanwees (`art7_114_taxateur`), met de onderhoudstoestand erin. Ook is op die dag aan art. 7:122 lid 1–5 voldaan: de koper is ingelicht en het bindende aanbod is al gedaan. Tussen aanbod en akte hoeven geen veertien dagen te zitten; die gelden alleen voor het rapport.
Leeskeuze: "niet … dan nadat" zij "ten minste veertien dagen de tijd hebben gehad" vraagt veertien hele dagen: de dag van ontvangst telt niet mee en de akte volgt pas na de veertiende dag, zoals bij de twee maanden van art. 7:128a lid 1. Andere lezing: het kan al op de veertiende dag. -/
@[artikel "7:114" 5, artikel "7:114" 6]
def Huurkoopverlijden.mag (v : Huurkoopverlijden) (d : Dag) : Bool := v.taxatieOntvangen.any (· + 14 < d) && v.onderhoudBeschreven && v.onderhoudBeoordeeld && art7_114_taxateur v.taxateurSamen v.taxateurKantonrechter == some v.opgemaaktDoor && v.informatie.voldoet && v.aanbod.volledig && decide (v.aanbod.gedaan ≤ d)

/-- **De huurkoper van een huis heeft geen bedenktijd achteraf (art. 7:2 lid 5), maar veertien hele dagen vooraf.** Kwam het rapport op dag 100, dan kan de akte vanaf dag 115. Doet de verkoper zijn bindende aanbod pas op dag 200, dan kan de akte niet eerder dan op die dag. -/
theorem art7_114_lid6_vooraf (s k : Option String) : let v : Huurkoopverlijden := { taxatieOntvangen := some 100, opgemaaktDoor := "Bakker", aanbod := { gedaan := 100 } }; let laat := { v with aanbod := { gedaan := 200 } }
    v.mag 115 = true ∧ v.mag 114 = false ∧ { v with taxatieOntvangen := none }.mag 115 = false ∧ { v with informatie := { volgensModel := false } }.mag 115 = false ∧ { v with aanbod := { gedaan := 100, exemplaar := false } }.mag 115 = false ∧ ({ huurkoop := true } : Woningkoop).beschermd = false ∧
    art7_114_taxateur (some "Bakker") k = some "Bakker" ∧ art7_114_taxateur none s = s ∧
    laat.mag 115 = false ∧ laat.mag 199 = false ∧ laat.mag 200 = true := ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **Een rapport van een taxateur die alleen de verkoper koos, telt niet.** Partijen wijzen hem samen aan, of anders doet de kantonrechter het. Kozen zij samen iemand, dan kan ook het rapport van een ander die plaats niet innemen. -/
theorem art7_114_lid6_taxateur : let v : Huurkoopverlijden := { taxatieOntvangen := some 100, opgemaaktDoor := "Bakker", aanbod := { gedaan := 100 } }
    { v with taxateurSamen := none }.mag 115 = false ∧ { v with taxateurSamen := none, taxateurKantonrechter := some "Bakker" }.mag 115 = true ∧ { v with taxateurSamen := none, taxateurKantonrechter := some "Visser" }.mag 115 = false ∧
    { v with taxateurSamen := some "Visser" }.mag 115 = false ∧ v.mag 115 = true := by decide

/-- **Een taxatierapport met alleen een bedrag is niet genoeg**: er moet in staan hoe het huis eraan toe is en wat dat betekent. Zonder dat kan de notaris de akte niet verlijden, hoelang partijen het rapport ook hebben. -/
theorem art7_114_lid5_onderhoud (d : Dag) : let v : Huurkoopverlijden := { taxatieOntvangen := some 100, opgemaaktDoor := "Bakker", aanbod := { gedaan := 100 } }
    { v with onderhoudBeschreven := false }.mag d = false ∧ { v with onderhoudBeoordeeld := false }.mag d = false ∧ v.mag 115 = true := by
  refine ⟨?_, ?_, by decide⟩ <;> simp [Huurkoopverlijden.mag]

/-! ## Tijdens de huurkoop (art. 7:105–7:107, 7:115 en 7:116) -/

/-- Art. 7:105: kan de huurkoper de kredietgever aanspreken als de leverancier van de zaak niet nakomt? Bij een samenstel van overeenkomsten, zoals bij art. 7:67 lid 2. -/
@[artikel "7:105"]
def Onroerendehuurkoop.kredietgeverAanspreken (h : Onroerendehuurkoop) (tekort leverancierAangesproken kreeg : Bool) : Bool := h.isHuurkoop && h.samenstel.any fun f => art7_67_kredietgeverAanspreken f.commercieleEenheid tekort leverancierAangesproken kreeg

/-- Art. 7:106: wat de huurkoper met de zaak mag, zolang hij geen eigenaar is: hetzelfde als bij goederenkrediet (art. 7:87). -/
@[artikel "7:106" 1, artikel "7:106" 2, artikel "7:106" 3]
def Onroerendehuurkoop.magGebruiken (h : Onroerendehuurkoop) (g : Kredietzaakgebruik) (afloop : Voorbehoudafloop := .openstaand) : Bool := h.isHuurkoop && g.mag afloop.eigendomOver

/-- Art. 7:107: kan de verkrijger de zaak van de huurkoper opeisen, of wordt hij zijn wederpartij? Geen van beide, al kan de huurkoop zelf wel worden overgedragen. -/
@[artikel "7:107" 1, artikel "7:107" 2]
def Onroerendehuurkoop.vervreemdingRaaktKoper (h : Onroerendehuurkoop) (v : Kredietzaakvervreemding) : Bool := v.magOpeisen h.isHuurkoop || v.verkrijgerWordtPartij h.isHuurkoop

/-- **De huurkoper van een huis mag erin wonen maar het niet verhuren of verbouwen**, en merkt niets van een verkoop van het huis. Zijn klacht over een gebrek kan hij ook bij de financier kwijt, als die bij de verkoop hoorde. -/
theorem art7_106_verbouwen (v : Kredietzaakvervreemding) : let h := voorbeeldHuurkoop
    h.magGebruiken (.gebruiken true) = true ∧ h.magGebruiken .veranderen = false ∧ h.magGebruiken .afstaan = false ∧ h.magGebruiken .veranderen .betaald = true ∧ h.vervreemdingRaaktKoper v = false ∧ { h with samenstel := some { goedVermeld := true } }.kredietgeverAanspreken true true false = true ∧
    h.kredietgeverAanspreken true true false = false ∧ { h with samenstel := some { goedVermeld := true } }.kredietgeverAanspreken true false false = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  have : voorbeeldHuurkoop.isHuurkoop = true := by decide
  simp [Onroerendehuurkoop.vervreemdingRaaktKoper, Kredietzaakvervreemding.magOpeisen, Kredietzaakvervreemding.verkrijgerWordtPartij, this]

/-- Zonder huurkoop is er geen bescherming: de nieuwe eigenaar kan de zaak opeisen, of wordt bij huur de nieuwe verhuurder. -/
theorem art7_107_geenHuurkoop : { voorbeeldHuurkoop with termijnen := [] }.vervreemdingRaaktKoper {} = true ∧ { voorbeeldHuurkoop with termijnen := [] }.vervreemdingRaaktKoper { huur := true } = true := by decide

/-- Art. 7:115: mag de huurkoper van woonruimte eerder aflossen, en onder welke voorwaarden? Altijd, met de regels van art. 7:127. -/
@[artikel "7:115"]
def Onroerendehuurkoop.vervroegdAflossen (h : Onroerendehuurkoop) (v : Aflosvoorwaarden) (kosten nadeel : Nat) : Option Nat := if h.vanWoonruimte then some (v.aflosvergoeding kosten nadeel) else none

/-- Een beding bij huurkoop van woonruimte (art. 7:116 lid 1 en 2). -/
@[artikel "7:116" 1, artikel "7:116" 2]
inductive Huurkoopbeding where
  /-- Lid 1: tijdens de looptijd een hogere koopprijs. `renteVolgens128`: een renteaanpassing die volgens art. 7:128 is vastgesteld; `indexcijferOverheid`: indexering met een van overheidswege vastgesteld cijfer. -/
  | hogerePrijs (renteVolgens128 indexcijferOverheid : Bool)
  /-- Lid 2: bij wanbetaling eindigt de overeenkomst vanzelf, of zonder ingebrekestelling. -/
  | eindeZonderIngebrekestelling
  deriving DecidableEq, Repr

/-- Art. 7:116 lid 1 en 2: mag het beding? -/
@[artikel "7:116" 1, artikel "7:116" 2]
def Huurkoopbeding.mag : Huurkoopbeding → Bool
  | .hogerePrijs rente index => rente || index
  | .eindeZonderIngebrekestelling => false

/-- De verkoper wil van de huurkoop af (art. 7:116 lid 3). -/
@[artikel "7:116" 3]
structure Huurkoopontbinding where
  /-- De ingebrekestelling: de dag waarop zij werd ontvangen, en de laatste dag van de gestelde termijn. -/
  ingebreke : Option (Dag × Dag)
  /-- Hij nodigde de koper uit om over de achterstand te praten. -/
  uitgenodigd : Bool := true
  /-- Dat kan in redelijkheid niet van hem worden gevergd. -/
  nietTeVergen : Bool := false
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 7:116 lid 3: mag de verkoper op dag `op` ontbinden of beëindigen? Na een termijn van ten minste twee maanden, en een uitnodiging tot overleg. Leeskeuze: "tenzij" slaat op beide eisen, zoals bij art. 7:128a, maar een ingebrekestelling blijft nodig (lid 2). -/
@[artikel "7:116" 2, artikel "7:116" 3]
def Huurkoopontbinding.mag (o : Huurkoopontbinding) : Bool := o.ingebreke.any fun (ontvangen, tot) => o.nietTeVergen || (decide (maandenLater ontvangen 2 ≤ tot) && decide (tot < o.op) && o.uitgenodigd)

/-- **Eén gemiste termijn kost de huurkoper zijn huis niet: de verkoper moet hem twee maanden geven en met hem praten.** Een clausule dat de koop vanzelf eindigt, helpt de verkoper niet, en een hogere prijs "wegens marktontwikkeling" evenmin. -/
theorem art7_116_tweeMaanden : let i := Datum.nr ⟨2026, 3, 2⟩; let o : Huurkoopontbinding := { ingebreke := some (i, Datum.nr ⟨2026, 5, 2⟩), op := Datum.nr ⟨2026, 5, 3⟩ }
    o.mag = true ∧ { o with op := Datum.nr ⟨2026, 5, 2⟩ }.mag = false ∧ { o with ingebreke := some (i, Datum.nr ⟨2026, 5, 1⟩) }.mag = false ∧ { o with uitgenodigd := false }.mag = false ∧ { o with ingebreke := none, nietTeVergen := true }.mag = false ∧ { o with uitgenodigd := false, nietTeVergen := true }.mag = true ∧
    [Huurkoopbeding.hogerePrijs false false, .hogerePrijs true false, .hogerePrijs false true, .eindeZonderIngebrekestelling].map (·.mag) = [false, true, true, false] ∧ voorbeeldHuurkoop.vervroegdAflossen { vergoeding := true } 9000 5000 = some 5000 ∧ { voorbeeldHuurkoop with woning := false }.vervroegdAflossen {} 9000 5000 = none := by decide +kernel

/-! ## Ontbinden, terugbetalen en eigenaar worden (art. 7:108–7:111) -/

/-- Art. 7:108 lid 1: wat de verkoper na ontbinding wegens wanbetaling moet verrekenen. Als bij art. 7:92, maar alleen voor de verkoper; bij goederenkrediet geldt het voor beide partijen. -/
@[artikel "7:108" 1]
def huurkoopverrekening (vanVerkoper : Bool) (bijInStandBlijven naOntbinding : Nat) : Nat := if vanVerkoper then verrekeningNaOntbinding bijInStandBlijven naOntbinding else 0

/-- **Is het huis meer waard geworden dan de restschuld, dan is de winst na wanbetaling niet voor de verkoper.** Tot hij die betaalt, mag de koper in het huis blijven (art. 7:109). -/
theorem art7_108_winst (d : Dag) : let winst := huurkoopverrekening true 15000000 (waardeTerugontvangen 14000000 (some 20000000))
    winst = 5000000 ∧ huurkoopverrekening false 15000000 20000000 = 0 ∧ kredietnemerHoudtZaak { openstaand := winst, vorderingOntstaan := d, inMachtSinds := d } false = true ∧ kredietnemerHoudtZaak { openstaand := huurkoopverrekening true 15000000 14000000, vorderingOntstaan := d, inMachtSinds := d } false = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Hoe de verkoper de eigendom laat overgaan (art. 7:110). -/
@[artikel "7:110"]
inductive Huurkooplevering where
  /-- Een notariële leveringsakte. -/ | leveringsakte
  /-- De notariële verklaring dat de voorwaarde van een al ingeschreven levering is vervuld (art. 30 Kadasterwet). -/ | verklaringVoorwaarde
  deriving DecidableEq, Repr

vereist Kadasterwet art "30" lid 1 voor Huurkooplevering omdat "art. 7:110: de notariële verklaring dat de voorwaarde is vervuld"

/-- Art. 7:110: aan welke akte moet de verkoper onverwijld meewerken? Als prijs, rente en kosten zijn voldaan, de koper op een andere manier is bevrijd of de vordering is verjaard. -/
@[artikel "7:110"]
def Voorbehoudafloop.huurkooplevering (a : Voorbehoudafloop) (alVoorwaardelijkGeleverd : Bool) : Option Huurkooplevering := match a with
  | .openstaand => none
  | _ => some (if alVoorwaardelijkGeleverd then .verklaringVoorwaarde else .leveringsakte)

/-- Art. 7:110: is alles betaald: de koopprijs, de rente erover en de kosten voor de koper, met die van de overdracht? -/
@[artikel "7:110"]
def huurkoopAfloop (prijs rente kosten betaald : Nat) : Voorbehoudafloop := if prijs + rente + kosten ≤ betaald then .betaald else .openstaand

/-- **Na de laatste termijn moet de verkoper naar de notaris; een euro te weinig en het hoeft nog niet.** Bij een fiets gaat de eigendom dan vanzelf over (art. 3:92), bij een huis niet. -/
theorem art7_110_laatsteTermijn (v : Bool) : (huurkoopAfloop 20000000 5000000 200000 25200000).huurkooplevering false = some .leveringsakte ∧ (huurkoopAfloop 20000000 5000000 200000 25199999).huurkooplevering v = none ∧ Voorbehoudafloop.vorderingVerjaard.huurkooplevering true = some .verklaringVoorwaarde ∧
    (huurkoopAfloop 20000000 5000000 200000 25200000).eigendomOver = true ∧ (Voorbehoudafloop.afstand true).huurkooplevering false = some .leveringsakte ∧ voorbeeldGrond.registergoed = true := by cases v <;> decide

/-- Art. 7:111: verkrijgt de huurkoper van een onbevoegde verkoper? Volgens art. 3:88, met zijn wetenschap op het tijdstip van inschrijving van de akte van huurkoop in plaats van bij de levering. -/
@[artikel "7:111"]
def Overdracht.verkrijgtHuurkoper (o : Overdracht) (v : Verkrijgerspositie) (bijInschrijvingHuurkoop : Wetenschap) : Bool := o.verkrijgt { v with wetenschap := bijInschrijvingHuurkoop }

/-- **Ontdekt de huurkoper na jaren betalen dat de verkoper geen eigenaar was, dan schaadt dat hem niet**; een gewone koper moet nog bij de levering te goeder trouw zijn. Wist hij het al bij de akte, dan verkrijgt hij niet. -/
theorem art7_111_laterOntdekt : let o : Overdracht := { goed := voorbeeldGrond, bevoegd := false, levering := .akteEnInschrijving }; let nu : Verkrijgerspositie := { wetenschap := { kende := true }, oorzaak := .gebrekInVroegereTitelOfLevering }
    o.verkrijgtHuurkoper nu {} = true ∧ o.verkrijgt nu = false ∧ o.verkrijgtHuurkoper nu { kende := true } = false ∧ o.verkrijgtHuurkoper { nu with oorzaak := .anders } {} = false := by decide

/-! ## Wat partijen niet mogen afspreken (art. 7:112 en 7:117) -/

/-- Art. 7:112 en 7:117: het gevolg van een beding dat van dit artikel afwijkt. Van 7:101–7:104, 7:108, 7:110 en 7:111 kan niemand afwijken; bij woonruimte ook niet van 7:113 en 7:114, en niet ten nadele van de koper van 7:105, 7:106 lid 1 en 2, 7:107, 7:109, 7:115 en 7:116. -/
@[artikel "7:112", artikel "7:117"]
def Onroerendehuurkoop.beding (h : Onroerendehuurkoop) (artikel lid : Nat) (tenNadeleKoper : Bool) : Geldigheid :=
  if h.isHuurkoop && [101, 102, 103, 104, 108, 110, 111].contains artikel || h.vanWoonruimte && [113, 114].contains artikel then ({} : Wetsstrijd).gevolg .meerzijdig
  else if h.vanWoonruimte && ([105, 107, 109, 115, 116].contains artikel || (artikel == 106 && lid ≤ 2)) then halfdwingend tenNadeleKoper false
  else .geldig

/-- **Verhuren mag de verkoper toestaan, ook bij een woning**: van art. 7:106 lid 3 kan worden afgeweken. Van het recht om eerder af te lossen kan een bewoner geen afstand doen, een ondernemer wel. Afwijken van de verrekening is voor iedereen nietig, ook in het voordeel van de koper. -/
theorem art7_117_verhuren (n : Bool) : let w := voorbeeldHuurkoop; let z := { w with koper := ⟨false, true⟩ }
    w.beding 106 3 n = .geldig ∧ w.beding 106 2 true = .vernietigbaar ∧ w.beding 106 1 false = .geldig ∧ w.beding 115 1 true = .vernietigbaar ∧ z.beding 115 1 true = .geldig ∧ w.beding 108 1 n = .nietig ∧ z.beding 108 1 n = .nietig ∧ w.beding 114 1 n = .nietig ∧ z.beding 114 1 n = .geldig ∧
    [101, 102, 103, 104, 110, 111].all (fun a => z.beding a 1 false == .nietig) = true ∧ [105, 107, 109, 116].all (fun a => w.beding a 1 true == .vernietigbaar && z.beding a 1 true == .geldig) = true ∧ w.beding 113 1 false = .nietig := by cases n <;> decide

/-- **Wie een huis verhuurt met een koopplicht aan het eind, ontkomt niet aan de regels van huurkoop.** Een constructie met dezelfde strekking telt voor de hele afdeling als huurkoop, ook met maar één termijn: geen huurrecht, wonen mag, een nieuwe eigenaar kan de koper niet uitzetten, en afwijken van de verrekening is nietig.
Bij een winkelpand geldt dat ook, maar alleen met de algemene regels. -/
theorem art7_113_lid3_heleAfdeling : let h := { voorbeeldHuurkoop with termijnen := [130], zelfdeStrekking := true }; let winkel := { h with woning := false }
    h.onderafdelingen false = [2, 1] ∧ h.huurregelsGelden true = false ∧ h.magGebruiken (.gebruiken true) = true ∧ h.vervreemdingRaaktKoper {} = false ∧ h.beding 108 1 true = .nietig ∧ { h with samenstel := some { viaLeverancier := true } }.kredietgeverAanspreken true true false = true ∧
    winkel.onderafdelingen false = [1] ∧ winkel.huurregelsGelden true = false ∧ winkel.beding 108 1 true = .nietig ∧ winkel.beding 114 1 true = .geldig ∧ { h with zelfdeStrekking := false }.huurregelsGelden true = true ∧ { h with goed := voorbeeldFiets }.isHuurkoop = false := by decide

/-- De tekst van art. 7:114 lid 2 staat toe "de huurovereenkomst" in te schrijven, maar huurkoop is geen huur (art. 7:101 lid 3), en huur kan niet worden ingeschreven. Bedoeld is de huurkoopovereenkomst, zoals in art. 7:102 lid 1. -/
theorem art7_114_lid2_huurovereenkomst (h : Onroerendehuurkoop) (hh : h.isHuurkoop = true) : h.huurregelsGelden true = false ∧ InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false := by
  simp [Onroerendehuurkoop.huurregelsGelden, hh]; rfl

end Wetgeving.BurgerlijkWetboek
