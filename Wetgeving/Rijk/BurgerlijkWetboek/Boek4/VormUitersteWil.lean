import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.UitersteWil

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 4 en 5: vorm en herroeping van uiterste willen (art. 4:93–4:114)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een testament gaat via de notaris. Alleen voor kleine zaken (het codicil) en in nood kan het anders. Art. 4:99 is vervallen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## De notariële wil en de bewaargeving (art. 4:93–4:96) -/

/-- Een onderhandse uiterste wil (art. 4:95 lid 1 en 2). -/
@[artikel "4:95" 1, artikel "4:95" 2]
structure OnderhandseWil where
  /-- Lid 1: de erflater kon hem lezen. -/
  erflaterKonLezen : Bool := true
  ondertekend : Bool := true
  /-- Door een ander of met een machine geschreven. -/
  nietEigenhandig : Bool := false
  bladzijden : Nat := 1
  /-- Elke bladzijde is genummerd en met de handtekening gewaarmerkt. -/
  elkeBladzijdeGewaarmerkt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 2: moeten de bladzijden worden genummerd en gewaarmerkt? -/
@[artikel "4:95" 2]
def OnderhandseWil.waarmerkenNodig (o : OnderhandseWil) : Bool := o.nietEigenhandig && decide (1 < o.bladzijden)

/-- De akte van bewaargeving (art. 4:95 lid 3–5). -/
@[artikel "4:95" 3, artikel "4:95" 4, artikel "4:95" 5]
structure Bewaargeving where
  /-- Lid 3: de erflater overhandigde het stuk zelf en verklaarde dat het zijn uiterste wil is en aan lid 2 voldoet. -/
  overhandigdEnVerklaard : Bool := true
  notarisTekende : Bool := true
  erflaterTekende : Bool := true
  /-- Lid 5: verklaard dat hij door een met name genoemde oorzaak, opgekomen na het tekenen van de wil, niet kan tekenen, en dat staat in de akte. -/
  verhinderingOpgenomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:95 lid 4 en 5: is de akte van bewaargeving door de erflater ondertekend, of geldt zijn verklaring als handtekening? -/
@[artikel "4:95" 4, artikel "4:95" 5]
def Bewaargeving.erflaterHandtekening (b : Bewaargeving) : Bool := b.erflaterTekende || b.verhinderingOpgenomen

/-- Hoe een gewone uiterste wil is gemaakt (art. 4:94). -/
@[artikel "4:94"]
inductive Wilsakte where
  | notarieel (erflaterTekende notarisTekende andereVormvoorschriften : Bool)
  /-- Onderhands en aan een notaris in bewaring gegeven. `notarisTekendeWil`: de notaris tekende de wil zelf, terwijl de akte van bewaargeving ontbreekt. -/
  | inBewaring (wil : OnderhandseWil) (akte : Option Bewaargeving) (notarisTekendeWil : Bool)
  /-- Onderhands en gewoon thuis bewaard. -/
  | thuisbewaard
  deriving DecidableEq, Repr

/-- Art. 4:93–4:95 en 4:109: is de wil geldig, vernietigbaar of nietig? Een ontbrekende handtekening maakt nietig (lid 1 en 2), elk ander vormgebrek vernietigbaar (lid 4). `samenMetAnder`: in dezelfde akte als de wil van een ander (art. 4:93). -/
@[artikel "4:93", artikel "4:94", artikel "4:95" 1, artikel "4:95" 2, artikel "4:95" 3, artikel "4:109" 1, artikel "4:109" 2, artikel "4:109" 4]
def Wilsakte.geldigheid (samenMetAnder : Bool) (w : Wilsakte) : Geldigheid := if samenMetAnder then .nietig else match w with
  | .notarieel e n v => if !e || !n then .nietig else if v then .geldig else .vernietigbaar
  | .thuisbewaard => .nietig
  | .inBewaring o akte notarisTekendeWil =>
    if !o.ondertekend || !o.erflaterKonLezen then .nietig
    else match akte with
      | none => if notarisTekendeWil then .vernietigbaar else .nietig
      | some b =>
        if !b.erflaterHandtekening then .nietig
        else if !b.notarisTekende then (if notarisTekendeWil then .vernietigbaar else .nietig)
        else if b.overhandigdEnVerklaard && (!o.waarmerkenNodig || o.elkeBladzijdeGewaarmerkt) then .geldig else .vernietigbaar

/-- **Een zelfgeschreven testament in de la is niets waard**, en een testament dat een echtpaar samen in één akte maakt evenmin, ook niet bij de notaris. -/
theorem art4_93_samen (w : Wilsakte) : w.geldigheid true = .nietig ∧ Wilsakte.thuisbewaard.geldigheid false = .nietig ∧ (Wilsakte.notarieel true true true).geldigheid false = .geldig := by
  refine ⟨rfl, by decide, by decide⟩

/-- **Een geprint testament van twee bladzijden zonder nummers en parafen is aantastbaar, met de hand geschreven niet.** Eén bladzijde hoeft nooit gewaarmerkt. -/
theorem art4_95_geprint : let g : OnderhandseWil := { nietEigenhandig := true, bladzijden := 2 }
    (Wilsakte.inBewaring g (some {}) false).geldigheid false = .vernietigbaar ∧ (Wilsakte.inBewaring { g with nietEigenhandig := false } (some {}) false).geldigheid false = .geldig ∧
    (Wilsakte.inBewaring { g with bladzijden := 1 } (some {}) false).geldigheid false = .geldig := by decide

/-- **De notaris kan zijn eigen fout half goedmaken**: vergat hij de akte van bewaargeving maar tekende hij de wil, dan is die niet nietig maar vernietigbaar. Wie zijn hand brak, kan met een verklaring volstaan. -/
theorem art4_109_akteVergeten : (Wilsakte.inBewaring {} none true).geldigheid false = .vernietigbaar ∧ (Wilsakte.inBewaring {} none false).geldigheid false = .nietig ∧
    (Wilsakte.inBewaring {} (some { erflaterTekende := false }) false).geldigheid false = .nietig ∧ (Wilsakte.inBewaring {} (some { erflaterTekende := false, verhinderingOpgenomen := true }) false).geldigheid false = .geldig := by decide

/-- Art. 4:95 lid 3: mag een gesloten aangeboden stuk op de dag van overlijden open? Alleen als de voorwaarden zijn vervuld die de erflater bij de aanbieding noemde. -/
@[artikel "4:95" 3]
def art4_95_magOpen (gesloten : Bool) (voorwaardenVervuld : List Bool) : Bool := !gesloten || voorwaardenVervuld.all id

/-- Waar de onderhandse wil blijft (art. 4:95 lid 6): bij de minuten van de notaris die hem ontving, tot de erflater hem terughaalt (art. 4:113). -/
@[artikel "4:95" 6, artikel "4:113"]
def bewaarplaatsWil (teruggehaaldBijAkte : Bool) : Option String := if teruggehaaldBijAkte then none else some "minuten van de notaris"

/-- Art. 4:113, slot: is de wil door de teruggave herroepen? -/
@[artikel "4:113"]
def art4_113_herroepen (teruggehaaldBijAkte : Bool) : Bool := (bewaarplaatsWil teruggehaaldBijAkte).isNone

/-- **Wie zijn testament bij de notaris ophaalt, heeft het herroepen**, ook als hij het thuis zorgvuldig bewaart. Een gesloten wil blijft dicht zolang de genoemde voorwaarde niet is vervuld. -/
theorem art4_113_ophalen : art4_113_herroepen true = true ∧ art4_113_herroepen false = false ∧ art4_95_magOpen true [true, false] = false ∧ art4_95_magOpen true [] = true := by decide

/-- Wie moet bewijzen dat een in bewaring gegeven wil niet eigenhandig is ondertekend, geschreven of gewaarmerkt (art. 4:96 en 4:104 lid 3). -/
@[artikel "4:96", artikel "4:104" 3]
def art4_96_blijftStaan (betwist tegendeelBewezen : Bool) : Bool := !(betwist && tegendeelBewezen)

/-- **Twijfel over de handtekening is niet genoeg**: wie de wil bestrijdt, moet bewijzen dat zij vals is. -/
theorem art4_96_twijfel (b : Bool) : art4_96_blijftStaan b false = true ∧ art4_96_blijftStaan true true = false := by cases b <;> decide

/-! ## Het codicil (art. 4:97) -/

/-- Wat iemand in een codicil wil regelen (art. 4:97). -/
@[artikel "4:97"]
inductive Codicilinhoud where
  /-- a 1°: legaat van kleren, lijfstoebehoren en bepaalde lijfsieraden. -/
  | klerenOfSieraden
  /-- a 2°: legaat van bepaalde zaken uit de inboedel of bepaalde boeken. -/
  | inboedelOfBoeken
  /-- b: dat zulke goederen buiten een huwelijksgemeenschap vallen. -/
  | uitsluitingsclausule
  /-- c: wie persoonlijkheidsrechten uitoefent (Auteurswet en Wet op de naburige rechten). -/
  | persoonlijkheidsrechten
  /-- Al het andere: geld, een huis, een erfgenaam. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:97: is de beschikking in een codicil geldig? -/
@[artikel "4:97"]
def Codicilinhoud.geldig (i : Codicilinhoud) (geheelMetDeHand gedagtekend ondertekend : Bool) : Bool := i != .anders && geheelMetDeHand && gedagtekend && ondertekend

vereist Auteurswet art "25" lid 2 voor Codicilinhoud.geldig omdat "wie de maker aanwijst, oefent na zijn dood de persoonlijkheidsrechten uit"
vereist WetOpDeNaburigeRechten art "5" lid 2 voor Codicilinhoud.geldig omdat "hetzelfde voor de rechten van een uitvoerende kunstenaar"

/-- **Oma kan met een briefje haar ring nalaten, maar geen € 500**, en een getypt of ongedateerd briefje werkt nooit. -/
theorem art4_97_ring (i : Codicilinhoud) (h d o : Bool) : Codicilinhoud.klerenOfSieraden.geldig true true true = true ∧ Codicilinhoud.anders.geldig h d o = false ∧ i.geldig false d o = false ∧ i.geldig h false o = false := by
  simp [Codicilinhoud.geldig]

/-! ## Testamenten in nood (art. 4:98–4:108) -/

/-- De situatie waarin een noodtestament kan (art. 4:98, 4:101 en 4:102). -/
@[artikel "4:98" 1, artikel "4:98" 2, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
inductive Noodsituatie where
  /-- Art. 4:98 lid 1: een militair of ander lid van de krijgsmacht tijdens oorlog of burgeroorlog. -/
  | oorlog (krijgsgevangen : Bool)
  /-- Art. 4:98 lid 2: lid van een aangewezen deel van de krijgsmacht, voor een expeditie, verdediging, de internationale orde of een oproer. -/
  | aangewezenKrijgsmacht
  /-- Art. 4:101: op reis aan boord van een zeeschip of luchtvaartuig. -/
  | aanBoord
  /-- Art. 4:102: het gewone verkeer met notaris en consul is verboden of verbroken door een ramp, crisis, gevecht, besmettelijke ziekte of iets anders buitengewoons. -/
  | afgesneden
  deriving DecidableEq, Repr

/-- Voor wie een noodtestament wordt gemaakt. -/
@[artikel "4:98" 1, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
inductive Noodambtenaar where
  | officierKrijgsmacht
  | onderofficier
  | gezagvoerderOfEersteOfficier
  /-- Vervangt gezagvoerder en eerste officier als die er niet zijn. -/
  | plaatsvervangerAanBoord
  | consulairAmbtenaar
  | burgemeesterSecretarisOfWethouder
  | kandidaatNotaris
  | advocaat
  | officierBrandweer
  | aangewezenAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 4:98, 4:101 en 4:102: is deze persoon in deze situatie bevoegd? -/
@[artikel "4:98" 1, artikel "4:98" 2, artikel "4:98" 3, artikel "4:101", artikel "4:102"]
def Noodsituatie.bevoegd (n : Noodsituatie) (a : Noodambtenaar) : Bool := match n with
  | .oorlog gevangen => a == .officierKrijgsmacht || (gevangen && a == .onderofficier)
  | .aangewezenKrijgsmacht => a == .officierKrijgsmacht
  | .aanBoord => a == .gezagvoerderOfEersteOfficier || a == .plaatsvervangerAanBoord
  | .afgesneden => a != .onderofficier && a != .gezagvoerderOfEersteOfficier && a != .plaatsvervangerAanBoord

vereist BesluitBevoegdeAmbtenaarNoodtestament art "1" voor Noodsituatie.bevoegd omdat "welke ambtenaar de minister bevoegd heeft verklaard (art. 4:102)"

/-- **Tijdens een lockdown kan de burgemeester of een advocaat een testament opnemen, een huisarts niet**: die staat niet in de lijst. In krijgsgevangenschap is een sergeant genoeg. -/
theorem art4_102_burgemeester : Noodsituatie.afgesneden.bevoegd .burgemeesterSecretarisOfWethouder = true ∧ Noodsituatie.afgesneden.bevoegd .advocaat = true ∧
    (Noodsituatie.oorlog true).bevoegd .onderofficier = true ∧ (Noodsituatie.oorlog false).bevoegd .onderofficier = false ∧ Noodsituatie.aanBoord.bevoegd .officierKrijgsmacht = false := by decide

/-- Art. 4:98 lid 4: mag de officier meewerken als de erflater ook naar een notaris of consul kon? Nee, maar het testament blijft geldig als hij het toch doet. Hetzelfde bij bewaargeving (art. 4:104 lid 2). -/
@[artikel "4:98" 4, artikel "4:104" 2]
def art4_98_lid4 (kanNaarNotarisOfConsul : Bool) : Bool × Geldigheid := (!kanNaarNotarisOfConsul, .geldig)

/-- **De officier die het niet had mogen doen, maakt het testament niet slechter.** -/
theorem art4_98_ordevoorschrift (b : Bool) : (art4_98_lid4 b).2 = .geldig ∧ (art4_98_lid4 true).1 = false ∧ (art4_98_lid4 false).1 = true := ⟨rfl, rfl, rfl⟩

/-- Art. 4:100: bestaat de mogelijkheid van art. 4:98 nog? Zij eindigt pas als de Koning het einde van de oorlog heeft vastgesteld (lid 1), of het einde van de aanwijzing volgens een algemene maatregel van bestuur is bekendgemaakt (lid 2). -/
@[artikel "4:100" 1, artikel "4:100" 2, artikel "4:104" 2]
def art4_100_bestaatNog (eindeVastgesteldOfBekendgemaakt : Option Dag) (op : Dag) : Bool := !eindeVastgesteldOfBekendgemaakt.any (· ≤ op)

vereist BesluitBeeindigingMilitairNoodtestament art "1" voor art4_100_bestaatNog omdat "hoe het einde van een aanwijzing wordt bekendgemaakt (art. 4:100 lid 2)"

/-- Een getuige (art. 4:103 lid 2). -/
@[artikel "4:103" 2]
structure Testamentgetuige where
  meerderjarig : Bool
  verstaatTaal : Bool := true
  /-- Militair, of bezig een ramp of crisis te bestrijden. -/
  militairOfHulpverlener : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:103 lid 2: mag hij getuige zijn? Aan boord (art. 4:101) moet hij altijd meerderjarig zijn. -/
@[artikel "4:103" 2]
def Testamentgetuige.geschikt (g : Testamentgetuige) (n : Noodsituatie) : Bool := g.verstaatTaal && (g.meerderjarig || (g.militairOfHulpverlener && n != .aanBoord))

/-- Een noodtestament (art. 4:103–4:105). -/
@[artikel "4:103" 1, artikel "4:103" 3, artikel "4:104" 1, artikel "4:105"]
structure Noodtestament where
  situatie : Noodsituatie
  ambtenaar : Noodambtenaar
  /-- De omstandigheden van het artikel deden zich echt voor. -/
  omstandighedenJuist : Bool := true
  getuigen : List Testamentgetuige
  /-- Lid 1 en 3: ondertekend, of verklaard dat en waarom hij dat niet kon, opgenomen in de akte. -/
  erflaterTekendeOfVerklaarde : Bool := true
  getuigenTekendenOfVerklaarden : Bool := true
  ambtenaarTekende : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:103, 4:108 en 4:109 lid 1, 3 en 4: hoe het noodtestament ervoor staat. `binnenZesMaanden`: de erflater overleed binnen zes maanden nadat hij het maakte; dan is een wil onder de verkeerde omstandigheden niet nietig maar vernietigbaar. -/
@[artikel "4:103" 1, artikel "4:103" 2, artikel "4:103" 3, artikel "4:108", artikel "4:109" 1, artikel "4:109" 3, artikel "4:109" 4]
def Noodtestament.geldigheid (t : Noodtestament) (binnenZesMaanden : Bool) : Geldigheid :=
  if !t.erflaterTekendeOfVerklaarde || !t.ambtenaarTekende || !t.situatie.bevoegd t.ambtenaar then .nietig
  else if !t.omstandighedenJuist then (if binnenZesMaanden then .vernietigbaar else .nietig)
  else if (t.getuigen.filter (·.geschikt t.situatie)).length < 2 || !t.getuigenTekendenOfVerklaarden then .vernietigbaar else .geldig

/-- **Een soldaat van zeventien mag bij een testament te velde getuige zijn, een passagier van zeventien op zee niet.** Met één goede getuige is het testament niet nietig maar aantastbaar. -/
theorem art4_103_zeventien : let jong : Testamentgetuige := { meerderjarig := false, militairOfHulpverlener := true }
    ({ situatie := .oorlog false, ambtenaar := .officierKrijgsmacht, getuigen := [jong, jong] } : Noodtestament).geldigheid false = .geldig ∧
    ({ situatie := .aanBoord, ambtenaar := .gezagvoerderOfEersteOfficier, getuigen := [jong, jong] } : Noodtestament).geldigheid false = .vernietigbaar := by decide

/-- **Wie ten onrechte dacht dat er geen notaris te bereiken was, heeft een testament dat alleen telt als hij kort daarna sterft**, en dan nog kan het worden vernietigd. -/
theorem art4_108_vergissing (g : List Testamentgetuige) : ({ situatie := .afgesneden, ambtenaar := .advocaat, omstandighedenJuist := false, getuigen := g } : Noodtestament).geldigheid true = .vernietigbaar ∧
    ({ situatie := .afgesneden, ambtenaar := .advocaat, omstandighedenJuist := false, getuigen := g } : Noodtestament).geldigheid false = .nietig := ⟨rfl, rfl⟩

/-- Een onderhandse wil in nood (art. 4:104 en 4:105). -/
@[artikel "4:104" 1, artikel "4:105"]
structure OnderhandsInNood where
  ondertekend : Bool := true
  /-- In bewaring gegeven bij een bevoegd persoon, in tegenwoordigheid van twee getuigen, met een akte (art. 4:104 lid 1). -/
  inBewaring : Bool := false
  gedagtekend : Bool := false
  /-- Hij had redelijkerwijs alsnog een gewone of een noodwil kunnen maken (art. 4:105). -/
  hadAndersGekund : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:104 lid 1 en 4:105: is de wil geldig? -/
@[artikel "4:104" 1, artikel "4:105"]
def OnderhandsInNood.geldig (o : OnderhandsInNood) : Bool := o.ondertekend && (o.inBewaring || (o.gedagtekend && !o.hadAndersGekund))

/-- **Een gedateerd briefje van iemand die op een afgesloten eiland sterft, kan een volledig testament zijn.** Dat kan nergens anders: thuis geldt zo'n briefje alleen voor kleren en spullen. -/
theorem art4_105_briefje : ({ gedagtekend := true } : OnderhandsInNood).geldig = true ∧ ({} : OnderhandsInNood).geldig = false ∧ ({ gedagtekend := true, hadAndersGekund := true } : OnderhandsInNood).geldig = false ∧
    Wilsakte.thuisbewaard.geldigheid false = .nietig := by decide

/-- Art. 4:106: moet wie een akte van uiterste wil, bewaargeving of terugneming onder zich heeft, haar naar het testamentenregister sturen? Een gewone notaris of consul niet. -/
@[artikel "4:106" 1, artikel "4:106" 2]
def art4_106_opsturen (vanNoodtestament doorGewoonBevoegdeNotarisOfConsul : Bool) : Bool := vanNoodtestament && !doorGewoonBevoegdeNotarisOfConsul

/-- **De kapitein moet het testament dat hij opnam opsturen, de notaris hoeft dat volgens dit artikel niet.** -/
theorem art4_106_kapitein : art4_106_opsturen true false = true ∧ art4_106_opsturen true true = false ∧ art4_106_opsturen false false = false := by decide

/-- Art. 4:107: de laatste dag waarop het overlijden de noodwil nog onaantastbaar laat: zes maanden na het einde van de mogelijkheid, en telkens een maand langer als hij de laatste maand geen wil kon maken. -/
@[artikel "4:107" 1, artikel "4:107" 2]
def art4_107_houdbaarTot (mogelijkheidGeeindigd : Dag) (maandenVerhinderd : Nat) : Dag := maandenLater mogelijkheidGeeindigd (6 + maandenVerhinderd)

/-- Art. 4:107 lid 1: is de noodwil door tijdsverloop vernietigbaar geworden? -/
@[artikel "4:107" 1]
def art4_107_vernietigbaar (mogelijkheidGeeindigd : Option Dag) (maandenVerhinderd : Nat) (overleden : Dag) : Bool := mogelijkheidGeeindigd.any fun e => decide (art4_107_houdbaarTot e maandenVerhinderd < overleden)

/-- **Wie de ramp overleeft, moet binnen een half jaar alsnog naar de notaris.** Zolang de noodtoestand duurt, loopt er niets; bij oorlog beslist de Koning wanneer die over is. -/
theorem art4_107_halfJaar : art4_107_vernietigbaar (some (Datum.nr ⟨2026, 1, 1⟩)) 0 (Datum.nr ⟨2026, 7, 2⟩) = true ∧ art4_107_vernietigbaar (some (Datum.nr ⟨2026, 1, 1⟩)) 1 (Datum.nr ⟨2026, 7, 2⟩) = false ∧
    (∀ d, art4_107_vernietigbaar none 0 d = false ∧ art4_100_bestaatNog none d = true) ∧ art4_100_bestaatNog (some 10) 10 = false := by
  refine ⟨by decide +kernel, by decide +kernel, fun d => ⟨rfl, rfl⟩, by decide⟩

/-- Art. 4:110: de termijnen van art. 4:54 gelden ook voor het vernietigen van een hele uiterste wil, bijvoorbeeld wegens een vormgebrek. -/
@[artikel "4:110"]
def art4_110_laatsteDag (k : Testamentkennis) : Option Dag := k.laatsteDag

/-- **Een vormfout die pas na drie jaar opvalt, is geen reden meer om het testament aan te tasten**; is de wil nietig, dan speelt geen termijn. -/
theorem art4_110_vormfout : art4_110_laatsteDag { dood := some (Datum.nr ⟨2020, 1, 1⟩), uitersteWil := some (Datum.nr ⟨2020, 1, 1⟩), vernietigingsgrond := some (Datum.nr ⟨2024, 1, 1⟩) } = some (Datum.nr ⟨2023, 1, 1⟩) := by decide +kernel

/-! ## Herroepen (art. 4:111, 4:112 en 4:114) -/

/-- In welke vorm iemand een beschikking wil herroepen. -/
@[artikel "4:111"]
inductive Herroepingsvorm where
  | uitersteWil (akte : Wilsakte)
  | codicil (geheelMetDeHand gedagtekend ondertekend : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:111: voor herroepen geldt dezelfde vorm als voor het maken. Een codicil kan dus alleen herroepen wat ook in een codicil gemaakt had kunnen worden. -/
@[artikel "4:111"]
def Herroepingsvorm.volstaat (v : Herroepingsvorm) (beschikking : Codicilinhoud) : Bool := match v with
  | .uitersteWil a => a.geldigheid false != .nietig
  | .codicil h d o => beschikking.geldig h d o

/-- **"Hierbij herroep ik mijn testament" op een briefje werkt niet voor een erfstelling, wel voor de ring uit een eerder codicil.** -/
theorem art4_111_briefje : (Herroepingsvorm.codicil true true true).volstaat .anders = false ∧ (Herroepingsvorm.codicil true true true).volstaat .klerenOfSieraden = true ∧
    (Herroepingsvorm.uitersteWil (.notarieel true true true)).volstaat .anders = true ∧ (Herroepingsvorm.uitersteWil .thuisbewaard).volstaat .anders = false := by decide

/-- Wat een latere uiterste wil met een eerdere beschikking doet (art. 4:112). -/
@[artikel "4:112"]
structure LatereWil where
  herroeptUitdrukkelijk : Bool := false
  maaktOnuitvoerbaar : Bool := false
  vervangt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:112: geldt de eerdere beschikking nog? -/
@[artikel "4:112"]
def LatereWil.eerdereBlijft (l : LatereWil) : Bool := !(l.herroeptUitdrukkelijk || l.maaktOnuitvoerbaar || l.vervangt)

/-- **Een nieuw testament wist het oude niet vanzelf**: wat er naast kan bestaan, blijft gelden. Daarom begint een testament meestal met een herroeping. -/
theorem art4_112_naastElkaar : ({} : LatereWil).eerdereBlijft = true ∧ ({ vervangt := true } : LatereWil).eerdereBlijft = false ∧ ({ herroeptUitdrukkelijk := true } : LatereWil).eerdereBlijft = false := by decide

/-- Art. 4:114: is een codicil herroepen doordat het stuk is vernietigd? `doorErflater`: `none` als niets is bewezen; dan wordt vermoed dat hij het zelf deed. -/
@[artikel "4:114"]
def art4_114_herroepen (stukVernietigd : Bool) (doorErflater : Option Bool) : Bool := stukVernietigd && doorErflater.getD true

/-- **Wie beweert dat een ander het codicil verscheurde, moet dat bewijzen**; lukt dat, dan geldt het nog, en is de dader onwaardig (art. 4:3). -/
theorem art4_114_verscheurd : art4_114_herroepen true none = true ∧ art4_114_herroepen true (some false) = false ∧ art4_3_onwaardig [(.knoeienMetUitersteWil, false)] = true := by decide

/-- Wie precies zes maanden na het einde van de nood sterft, heeft nog een goed noodtestament. -/
theorem art4_107_laatsteDag : art4_107_vernietigbaar (some (Datum.nr ⟨2026, 1, 1⟩)) 0 (Datum.nr ⟨2026, 7, 1⟩) = false := by decide +kernel

/-- **Elk van deze drie gebreken is op zichzelf genoeg voor nietigheid**: geen handtekening van de erflater, geen handtekening van de ambtenaar, of een onbevoegde. -/
theorem art4_109_elkGebrek (t : Noodtestament) (b : Bool) (h : t.erflaterTekendeOfVerklaarde = false ∨ t.ambtenaarTekende = false ∨ t.situatie.bevoegd t.ambtenaar = false) : t.geldigheid b = .nietig := by
  rcases h with h | h | h <;> simp [Noodtestament.geldigheid, h]

/-- **Mist een notariële wil één van beide handtekeningen, dan is hij nietig**; een ander vormgebrek maakt hem alleen vernietigbaar. -/
theorem art4_109_handtekening (b v : Bool) : (Wilsakte.notarieel false b v).geldigheid false = .nietig ∧ (Wilsakte.notarieel b false v).geldigheid false = .nietig ∧ (Wilsakte.notarieel true true false).geldigheid false = .vernietigbaar := by
  cases b <;> cases v <;> decide

end Wetgeving.BurgerlijkWetboek
