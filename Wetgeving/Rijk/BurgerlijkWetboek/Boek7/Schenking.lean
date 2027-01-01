import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Begunstigden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LastenEnVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Legaten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemePortie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.UitersteWil
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.VormUitersteWil
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 3: schenking (art. 7:176–7:188)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De omschrijvingen van schenking en gift (art. 7:175 en 7:186 lid 2) staan in `Overeenkomsten.lean`. Schenkingen die pas na de dood worden uitgevoerd lijken op een testament; daarvoor rekent deze titel met Boek 4. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Misbruik van omstandigheden (art. 7:176) -/

/-- Een beroep op misbruik van omstandigheden bij een schenking (art. 7:176). -/
@[artikel "7:176"]
structure Schenkingsmisbruik where
  /-- De schenker stelt feiten waaruit misbruik volgt. -/
  feitenGesteld : Bool := true
  notarieleAkte : Bool := false
  /-- Deze verdeling van de bewijslast is in strijd met de redelijkheid en billijkheid (oordeel). -/
  omkeringOnredelijk : Bool := false
  /-- De schenker heeft het misbruik bewezen; de begiftigde heeft het tegendeel bewezen. -/
  bewezen : Bool := false
  tegendeelBewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:176: moet de begiftigde bewijzen dat er geen misbruik was? -/
@[artikel "7:176"]
def Schenkingsmisbruik.bewijslastBegiftigde (m : Schenkingsmisbruik) : Bool := m.feitenGesteld && !m.notarieleAkte && !m.omkeringOnredelijk

/-- Art. 7:176 met art. 3:44 lid 4: de geldigheid van de schenking na bewijslevering. -/
@[artikel "7:176"]
def Schenkingsmisbruik.geldigheid (m : Schenkingsmisbruik) : Geldigheid := if (if m.bewijslastBegiftigde then !m.tegendeelBewezen else m.bewezen) then Gebrek.misbruikVanOmstandigheden.gevolg .meerzijdig else .geldig

/-- **Kreeg de buurvrouw € 50.000 van een kwetsbare man, dan moet zij bewijzen dat het in orde was.** Ging het langs de notaris, dan moet hij het misbruik zelf bewijzen. -/
theorem art7_176_buurvrouw : ({} : Schenkingsmisbruik).geldigheid = .vernietigbaar ∧ ({ tegendeelBewezen := true } : Schenkingsmisbruik).geldigheid = .geldig ∧ ({ notarieleAkte := true } : Schenkingsmisbruik).geldigheid = .geldig ∧ ({ notarieleAkte := true, bewezen := true } : Schenkingsmisbruik).geldigheid = .vernietigbaar ∧
    ({ feitenGesteld := false } : Schenkingsmisbruik).geldigheid = .geldig ∧ ({ omkeringOnredelijk := true } : Schenkingsmisbruik).geldigheid = .geldig := by decide

/-! ## Schenken na de dood (art. 7:177) -/

/-- Hoe een schenking is vastgelegd (art. 7:177 lid 1). -/
@[artikel "7:177" 1]
inductive Schenkingsakte where
  | notarieel
  /-- Een onderhandse akte, met de eisen van een codicil. -/ | onderhands (geheelMetDeHand gedagtekend ondertekend : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Een schenking die pas na het overlijden van de schenker moet worden uitgevoerd. -/
@[artikel "7:177" 1]
structure Doodsschenking where
  /-- Wat er wordt geschonken, naar de soorten van art. 4:97. -/
  inhoud : Codicilinhoud := .anders
  akte : Schenkingsakte
  /-- De schenker ging haar persoonlijk aan. -/
  persoonlijk : Bool := true
  /-- Zij is al tijdens zijn leven uitgevoerd. -/
  alUitgevoerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:177 lid 1: blijft zij na het overlijden bestaan? Met een notariële akte, of voor kleren, sieraden, inboedel en boeken met een briefje dat aan de eisen van een codicil voldoet, en alleen als hij haar persoonlijk aanging. -/
@[artikel "7:177" 1]
def Doodsschenking.blijftBestaan (s : Doodsschenking) : Bool := s.alUitgevoerd || (s.persoonlijk && match s.akte with
  | .notarieel => true
  | .onderhands h g o => (s.inhoud == .klerenOfSieraden || s.inhoud == .inboedelOfBoeken) && ({ geheelMetDeHand := h, gedagtekend := g, ondertekend := o } : Codicil).geldigheid s.inhoud == .geldig
  | .geen => false)

/-- **"Als ik dood ben krijg jij mijn auto" op een briefje is niets waard; de ring wel.** Wat zo blijft bestaan, geldt voor de legitieme en de schulden als legaat (art. 4:126); wat al is gegeven niet. -/
theorem art7_177_briefje : let briefje : Schenkingsakte := .onderhands true true true
    ({ akte := briefje } : Doodsschenking).blijftBestaan = false ∧ ({ akte := briefje, inhoud := .klerenOfSieraden } : Doodsschenking).blijftBestaan = true ∧ ({ akte := briefje, inhoud := .inboedelOfBoeken } : Doodsschenking).blijftBestaan = true ∧ ({ akte := briefje, inhoud := .persoonlijkheidsrechten } : Doodsschenking).blijftBestaan = false ∧
    ({ akte := .onderhands false true true, inhoud := .klerenOfSieraden } : Doodsschenking).blijftBestaan = false ∧ ({ akte := .notarieel } : Doodsschenking).blijftBestaan = true ∧ ({ akte := .notarieel, persoonlijk := false } : Doodsschenking).blijftBestaan = false ∧ ({ akte := .geen, alUitgevoerd := true } : Doodsschenking).blijftBestaan = true ∧
    ({ akte := .geen, inhoud := .klerenOfSieraden } : Doodsschenking).blijftBestaan = false ∧ GiftBijDode.gift.alsLegaat false = true ∧ GiftBijDode.gift.alsLegaat true = false := by decide

/-- **Voor een schenking na de dood is geen handtekening van de echtgenoot nodig** (art. 1:88 lid 4), voor dezelfde schenking bij leven wel. -/
theorem art7_177_echtgenoot (g : Bool) : (Handeling88.gift g true false).toestemmingNodig .gehuwd none = false ∧ (Handeling88.gift false false false).toestemmingNodig .gehuwd none = true := by cases g <;> decide

/-- Hoe een schenking bij dode wordt herroepen (art. 7:177 lid 2). -/
@[artikel "7:177" 2]
inductive Schenkingsherroeping where
  /-- Een verklaring aan de begiftigde. -/ | verklaring (b : Bezorging)
  /-- In een testament, zonder het de begiftigde te vertellen. -/ | uitersteWil (overleden : Dag)
  deriving DecidableEq, Repr

/-- Art. 7:177 lid 2: vanaf welke dag is zij herroepen? Alleen als die bevoegdheid is bedongen. -/
@[artikel "7:177" 2]
def Schenkingsherroeping.werktVanaf (h : Schenkingsherroeping) (bedongen : Bool) : Option Dag := if bedongen then (match h with | .verklaring b => b.werktOp | .uitersteWil d => some d) else none

/-- **Oma kan haar belofte stilletjes in haar testament intrekken**, als zij zich dat recht had voorbehouden. Per brief werkt het pas als die aankomt. -/
theorem art7_177_stilletjes (d : Dag) (h : Schenkingsherroeping) : (Schenkingsherroeping.uitersteWil d).werktVanaf true = some d ∧ h.werktVanaf false = none ∧ (Schenkingsherroeping.verklaring ⟨none, d, false, none⟩).werktVanaf true = none := by
  refine ⟨rfl, by simp [Schenkingsherroeping.werktVanaf], by simp [Schenkingsherroeping.werktVanaf, Bezorging.werktOp]⟩

/-! ## Schenken aan de zorgverlener (art. 7:178) -/

/-- Wie de schenking krijgt en wanneer (art. 7:178 lid 1 en 2). -/
@[artikel "7:178" 1, artikel "7:178" 2]
inductive Zorgbegiftigde where
  /-- Lid 1: een zorgverlener of geestelijk verzorger. `tijdensZiekte`: gedaan tijdens een ziekte van de schenker; `verleentBijstand`: hij staat hem daarbij bij. -/
  | verzorger (tijdensZiekte verleentBijstand : Bool)
  /-- Lid 2: wie een instelling voor bejaarden of geestelijk gestoorden exploiteert, leidt of er werkt. `tijdensVerblijf`: gedaan terwijl de schenker er verbleef. -/
  | instelling (tijdensVerblijf : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:178 lid 1 en 2: is hij een persoon aan wie niet zonder risico wordt geschonken? -/
@[artikel "7:178" 1, artikel "7:178" 2]
def Zorgbegiftigde.kwetsbaar : Zorgbegiftigde → Bool
  | .verzorger z b => z && b
  | .instelling v => v
  | .ander => false

/-- Art. 7:178 lid 1–3: de geldigheid van de schenking. Een schenking via een tussenpersoon telt mee, met de regel van art. 4:62 lid 2 en 3. -/
@[artikel "7:178" 1, artikel "7:178" 2, artikel "7:178" 3]
def Zorgbegiftigde.geldigheid (z : Zorgbegiftigde) (via : Tussenpersoon := .zelf) (bandMetSchenker : BandMetErflater := {}) : Geldigheid := art4_62_geldigheid z.kwetsbaar via bandMetSchenker

/-- **Een schenking aan de verpleegkundige is vernietigbaar, ook als het geld naar haar man gaat, en ook als zij een nicht is.** Bij een testament maakt familie tot de vierde graad wel een uitzondering en telt alleen de laatste ziekte (art. 4:59 en 4:60). Ook een passend bedankje is hier niet uitgezonderd. -/
theorem art7_178_verpleegkundige : let z : Zorgbegiftigde := .verzorger true true
    z.geldigheid = .vernietigbaar ∧ z.geldigheid .naasteVanUitgeslotene = .vernietigbaar ∧ z.geldigheid .naasteVanUitgeslotene { bloedverwant := some ⟨0, 1⟩ } = .geldig ∧ (Zorgbegiftigde.verzorger false true).geldigheid = .geldig ∧ (Zorgbegiftigde.verzorger true false).geldigheid = .geldig ∧ (Zorgbegiftigde.instelling true).geldigheid = .vernietigbaar ∧
    (Zorgbegiftigde.instelling false).geldigheid = .geldig ∧ Zorgbegiftigde.ander.geldigheid = .geldig ∧ z.geldigheid .zelf { bloedverwant := some ⟨2, 2⟩ } = .vernietigbaar ∧ (Vertrouwenspositie.zorgverlener true true).uitgesloten { bloedverwant := some ⟨2, 2⟩ } = false ∧ (Vertrouwenspositie.zorgverlener true true).uitgesloten {} (.legaat true) = false := by decide

/-- Art. 7:178 lid 4 en 5: de laatste dag om te vernietigen: drie jaar na het einde van de ziekte of het verblijf; na het overlijden voor wie nadeel lijdt ook hoogstens de termijn van art. 4:54. -/
@[artikel "7:178" 4, artikel "7:178" 5]
def art7_178_laatsteDag (ziekteOfVerblijfGeeindigd : Option Dag) (naOverlijden : Option Testamentkennis) : Option Dag :=
  let drieJaar := ziekteOfVerblijfGeeindigd.map (termijnEinde · 3)
  naOverlijden.elim drieJaar fun k => eerste drieJaar k.laatsteDag

/-- Art. 7:178 lid 5: hoeveel van de schenking na het overlijden wordt vernietigd: niet meer dan het nadeel van wie zich erop beroept, zoals bij een testament (art. 4:62 lid 1). -/
@[artikel "7:178" 5]
def art7_178_vernietigd (schenking nadeel : Nat) : Nat := art4_62_vernietigd schenking nadeel

/-- **De erfgenamen hebben een jaar nadat zij het ontdekten, en nooit langer dan drie jaar na het verblijf.** Zolang de ziekte duurt, loopt er voor de schenker geen termijn. -/
theorem art7_178_termijn : let e := Datum.nr ⟨2024, 5, 1⟩; let k (g : Datum) : Testamentkennis := { dood := some e, uitersteWil := some e, vernietigingsgrond := some g.nr }
    art7_178_laatsteDag (some e) none = some (Datum.nr ⟨2027, 5, 1⟩) ∧ art7_178_laatsteDag none none = none ∧ art7_178_laatsteDag (some e) (some (k ⟨2025, 1, 10⟩)) = some (Datum.nr ⟨2026, 1, 10⟩) ∧ art7_178_laatsteDag (some e) (some (k ⟨2026, 12, 1⟩)) = some (Datum.nr ⟨2027, 5, 1⟩) ∧ art7_178_vernietigd 5000000 2000000 = 2000000 ∧ art7_178_vernietigd 5000000 9000000 = 5000000 := by decide +kernel

/-- **Eindigt het verblijf op 28 februari 2025, dan is 29 februari 2028 de laatste dag**: de drie jaar tellen zoals bij een andere vernietiging (art. 3:52). -/
theorem art7_178_schrikkeldag : let e := Datum.nr ⟨2025, 2, 28⟩
    art7_178_laatsteDag (some e) none = some (Datum.nr ⟨2028, 2, 29⟩) ∧ art7_178_laatsteDag (some e) none = (Vernietigingsgrond.andere (some e)).laatsteDag := by decide +kernel

/-! ## Het aanbod en de dood (art. 7:179–7:181) -/

/-- Een aanbod om te schenken van iemand die is overleden (art. 7:179). -/
@[artikel "7:179" 1, artikel "7:179" 2]
structure Schenkingsaanbod where
  /-- Lid 1: de aanbieder kon het bij zijn overlijden nog herroepen (art. 6:219). -/
  herroepbaar : Bool := true
  /-- Lid 1: uit een overeenkomst of het aanbod volgt dat het blijft gelden. -/
  andersBepaald : Bool := false
  /-- Lid 2: een uitloving voor een bepaalde tijd, waarbinnen hij overleed. -/
  uitlovingVoorBepaaldeTijd : Bool := false
  /-- Lid 2: er was een gewichtige reden tot herroeping, of het overlijden is dat zelf. -/
  gewichtigeReden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:179: vervalt het door zijn dood? Een gewoon aanbod niet (art. 6:222), een aanbod tot schenking wel als het herroepbaar was, en een uitloving voor bepaalde tijd bij een gewichtige reden (art. 6:220). -/
@[artikel "7:179" 1, artikel "7:179" 2]
def Schenkingsaanbod.vervalt (a : Schenkingsaanbod) : Bool := if a.uitlovingVoorBepaaldeTijd then (art6_220_uitloving true a.gewichtigeReden true false none).1 else a.herroepbaar && !a.andersBepaald

/-- Art. 7:179 lid 2, slot: de schadeloosstelling die de rechter kan toekennen aan wie al aan de uitgeloofde prestatie was begonnen (art. 6:220 lid 2). -/
@[artikel "7:179" 2]
def Schenkingsaanbod.schadeloosstelling (a : Schenkingsaanbod) (begonnen : Bool) (rechter : Option Nat) : Nat := if a.uitlovingVoorBepaaldeTijd then (art6_220_uitloving true a.gewichtigeReden true begonnen rechter).2 else 0

/-- **Een aangeboden cadeau sterft met de gever, een aangeboden koop niet** (art. 6:222). Was het aanbod onherroepelijk, dan kan het nog worden aangenomen. Wie al aan een uitgeloofde opdracht werkte, kan een vergoeding krijgen, maar niet als de uitloving blijft staan omdat er geen gewichtige reden is: dan kan hij de beloning zelf nog verdienen. -/
theorem art7_179_sterft : ({} : Schenkingsaanbod).vervalt = true ∧ art6_221_aanbodVervallen false true false true true false false = false ∧ ({ herroepbaar := false } : Schenkingsaanbod).vervalt = false ∧ ({ andersBepaald := true } : Schenkingsaanbod).vervalt = false ∧ ({ uitlovingVoorBepaaldeTijd := true } : Schenkingsaanbod).vervalt = false ∧
    ({ uitlovingVoorBepaaldeTijd := true, gewichtigeReden := true } : Schenkingsaanbod).vervalt = true ∧ ({ uitlovingVoorBepaaldeTijd := true, gewichtigeReden := true } : Schenkingsaanbod).schadeloosstelling true (some 500) = 500 ∧ ({ uitlovingVoorBepaaldeTijd := true, gewichtigeReden := true } : Schenkingsaanbod).schadeloosstelling false (some 500) = 0 ∧
    ({} : Schenkingsaanbod).schadeloosstelling true (some 500) = 0 ∧ ({ uitlovingVoorBepaaldeTijd := true } : Schenkingsaanbod).schadeloosstelling true (some 500) = 0 := by decide

/-- Art. 7:180: het lot van "schenkingen onder een ontbindende voorwaarde en een daarbij aansluitende schenking onder opschortende voorwaarde": de dertig jaar van art. 4:140 lid 1, behalve als het geschonkene bij de dood van de eerste begiftigde of eerder naar een ander gaat die dat beleeft (art. 4:141).
`soort`: om welke van de twee schenkingen het gaat. Sluiten zij niet op elkaar aan (`paar.aansluitend`), zoals bij één losse voorwaardelijke schenking, dan geldt het artikel niet en is er geen grens. Leeskeuze: de dertig jaar tellen vanaf het overlijden van de schenker. -/
@[artikel "7:180"]
def art7_180_lot (soort : Voorwaarde) (schenkerOverleden : Dag) (paar : Tweetrapsmaking) (op : Dag) : Voorwaardelot :=
  if paar.aansluitend then ({ soort := soort, overleden := schenkerOverleden, tweetraps := some paar } : Langlopendevoorwaarde).lot op else .loopt

/-- **"Eerst voor mijn dochter, na haar dood voor mijn kleinkind" blijft ook na dertig jaar gelden.** Gaat het niet bij haar dood of eerder over, of hoeft het kleinkind dat niet te beleven, dan houdt het paar na dertig jaar op. -/
theorem art7_180_tweetraps (s : Voorwaarde) (d op : Dag) : let o := Datum.nr ⟨1996, 3, 1⟩; let dertig := Datum.nr ⟨2026, 3, 1⟩
    art7_180_lot s d {} op = .loopt ∧ art7_180_lot .opschortend o { bijDoodBezwaardeOfEerder := false } dertig = .beschikkingVervalt ∧ art7_180_lot .ontbindend o { alsVerwachterOverleeft := false } dertig = .voorwaardeVervalt ∧
    art7_180_lot .ontbindend o { alsVerwachterOverleeft := false } (dertig - 1) = .loopt := by
  refine ⟨by simp [art7_180_lot, Langlopendevoorwaarde.lot, Tweetrapsmaking.valtOnder141], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **"Je krijgt duizend euro als je trouwt" kent geen grens van dertig jaar**: art. 7:180 gaat alleen over twee schenkingen die op elkaar aansluiten. In een testament geldt de grens voor zo'n losse voorwaarde wel (art. 4:140). -/
theorem art7_180_losseVoorwaarde (s : Voorwaarde) (d op : Dag) (b v : Bool) : art7_180_lot s d ⟨false, b, v⟩ op = .loopt ∧
    ({ soort := .opschortend, overleden := Datum.nr ⟨1996, 3, 1⟩ } : Langlopendevoorwaarde).lot (Datum.nr ⟨2026, 3, 1⟩) = .beschikkingVervalt := ⟨rfl, by decide +kernel⟩

/-- Art. 7:181: kan deze persoon een aanbod aannemen dat na de dood van de schenker is blijven gelden? Alleen wie toen bestond, met dezelfde drie uitzonderingen als bij een testament (art. 4:56 lid 2–4): latere afstammelingen en wie het onverteerde krijgt.
Leeskeuze: ging de rechtspersoon aan wie het aanbod was gedaan voor het overlijden op in een andere, dan kan die het aannemen, zoals bij een testament (art. 4:56 lid 1). Lid 1 sluit alleen uit wie "nog niet bestond". Andere lezing: art. 7:181 heeft de zin over fusie en splitsing niet, dus dan kan niemand het aannemen. -/
@[artikel "7:181" 1, artikel "7:181" 2]
def art7_181_kanAanvaarden (a : Schenkingsaanbod) (b : Bevoordeelde) : Bool := !a.vervalt && b.kanKrijgen

/-- **Een kleinkind dat nog geboren moet worden, kan zelf geen cadeau van zijn overleden opa aannemen, maar wel de tweede in de rij zijn.** Hetzelfde geldt bij een testament. -/
theorem art7_181_ongeboren : let a : Schenkingsaanbod := { herroepbaar := false }
    art7_181_kanAanvaarden a .nogNietBestaand = false ∧ art7_181_kanAanvaarden a (.naEerste true true) = true ∧ art7_181_kanAanvaarden a (.verwachterVanOverschot ⟨0, 2⟩ true) = true ∧ art7_181_kanAanvaarden a (.verwachterVanOverschot ⟨3, 4⟩ true) = false ∧ art7_181_kanAanvaarden a (.mens .leeft) = true ∧ art7_181_kanAanvaarden {} (.mens .leeft) = false := by decide

/-- **Een gefuseerde stichting raakt een aanbod niet kwijt, een opgeheven stichting wel** (gekozen lezing). -/
theorem art7_181_fusie (f : Rechtsopvolging) : let a : Schenkingsaanbod := { herroepbaar := false }
    art7_181_kanAanvaarden a (.rechtspersoon false (some f)) = true ∧ art7_181_kanAanvaarden a (.rechtspersoon false none) = false ∧ art7_181_kanAanvaarden a (.rechtspersoon true none) = true := ⟨rfl, rfl, rfl⟩

/-! ## Schenking onder bewind (art. 7:182) -/

/-- Een bewind over een schenking (art. 7:182). -/
@[artikel "7:182" 1, artikel "7:182" 2]
structure Schenkingsbewind where
  /-- Lid 1: bepaald bij een schriftelijk aanbod. -/
  schriftelijkAanbod : Bool := true
  belang : Bewindbelang := { rechthebbende := true }
  /-- Lid 2 onder a: de dag waarop de schenking is uitgevoerd; daar beginnen de termijnen van Boek 4. -/
  uitgevoerd : Dag
  deriving DecidableEq, Repr

namespace Schenkingsbewind

/-- Art. 7:182 lid 1: is het bewind geldig ingesteld? -/
@[artikel "7:182" 1]
def geldig (b : Schenkingsbewind) : Bool := b.schriftelijkAanbod && b.belang.bestaat

/-- Art. 7:182 lid 2 onder a: kan de rechtbank het opheffen (art. 4:178 lid 2)? De vijf jaar tellen vanaf de uitvoering van de schenking. -/
@[artikel "7:182" 2]
def opheffingMogelijk (b : Schenkingsbewind) (r : Opheffingsreden) (doorBewindvoerder : Bool) (op : Dag) : Bool := b.geldig && r.verzoekMogelijk doorBewindvoerder b.belang b.uitgevoerd op

/-- Past deze opzegging bij het belang waarvoor het bewind is ingesteld? Art. 4:178 lid 1 gaat over een bewind "uitsluitend" voor de rechthebbende, art. 4:179 lid 2 over dat voor een ander en art. 4:180 lid 2 over een gemeenschappelijk belang. -/
@[artikel "7:182" 2]
def soortPast (b : Schenkingsbewind) : Opzegbaarbewind → Bool
  | .voorRechtspersoon => b.belang.rechthebbende && !b.belang.ander && !b.belang.gemeenschappelijk
  | .voorToekomstigeOfLast => b.belang.ander
  | .gemeenschappelijkBelang => b.belang.gemeenschappelijk
  | .overig => true

/-- Art. 7:182 lid 2 onder a: de dag waarop het door opzegging eindigt (art. 4:178 lid 1, 4:179 lid 2, 4:180 lid 2 en 4:181), ook hier geteld vanaf de uitvoering. -/
@[artikel "7:182" 2]
def opgezegdPer (b : Schenkingsbewind) (z : Bewindsopzegging) (soort : Opzegbaarbewind) : Option Dag := if b.geldig && b.soortPast soort then z.eindigtOp soort b.uitgevoerd else none

/-- Art. 7:182 lid 2 onder b: welk belang overblijft als schenker en begiftigde samen besluiten het op te heffen en dat schriftelijk aan de bewindvoerder melden. Alleen wat in het belang van een ander is ingesteld, blijft. -/
@[artikel "7:182" 2]
def naBesluit (b : Schenkingsbewind) (samenEnSchriftelijkGemeld : Bool) : Bewindbelang := if samenEnSchriftelijkGemeld then { b.belang with rechthebbende := false } else b.belang

end Schenkingsbewind

/-- **Vader en zoon kunnen het bewind over de schenking samen opheffen; na een erfenis kan dat niet**, want de erflater leeft niet meer (art. 4:178). Was het bewind er ook voor een ander, dan blijft het voor hem bestaan. -/
theorem art7_182_samenOpheffen (d : Dag) (m : Bool) : ({ uitgevoerd := d } : Schenkingsbewind).geldig = true ∧ ({ uitgevoerd := d, schriftelijkAanbod := false } : Schenkingsbewind).geldig = false ∧ ({ uitgevoerd := d, belang := {} } : Schenkingsbewind).geldig = false ∧ (({ uitgevoerd := d } : Schenkingsbewind).naBesluit true).bestaat = false ∧
    (({ uitgevoerd := d } : Schenkingsbewind).naBesluit false).bestaat = true ∧ (({ uitgevoerd := d, belang := { rechthebbende := true, ander := true } } : Schenkingsbewind).naBesluit true).bestaat = true ∧ ((Bewindseinde.gemeenschappelijkBesluit true true).rest { rechthebbende := true, ander := m }).bestaat = true := by cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Na vijf jaar kan de zoon de rechter vragen om zelf over zijn cadeau te beschikken**, gerekend vanaf de dag dat hij het kreeg, niet vanaf de dood van zijn vader. Een deelgenoot kan een gemeenschappelijk bewind dan opzeggen. -/
theorem art7_182_vijfJaar : let b : Schenkingsbewind := { uitgevoerd := Datum.nr ⟨2020, 3, 1⟩ }
    b.opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 1⟩) = false ∧ b.opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 2⟩) = true ∧ { b with schriftelijkAanbod := false }.opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 2⟩) = false ∧
    { b with belang := { gemeenschappelijk := true } }.opgezegdPer { gedaan := Datum.nr ⟨2025, 3, 2⟩ } .gemeenschappelijkBelang = some (Datum.nr ⟨2025, 4, 2⟩) ∧ { b with belang := {} }.opgezegdPer { gedaan := Datum.nr ⟨2025, 3, 2⟩ } .gemeenschappelijkBelang = none := by decide +kernel

/-- **Een bewind dat er alleen voor de zoon zelf is, kan hij na vijf jaar niet opzeggen**: dat kan alleen bij een gemeenschappelijk belang. Een stichting kan dat na dertig jaar wel, maar niet als het bewind er ook voor een ander is. -/
theorem art7_182_eigenBelang : let b : Schenkingsbewind := { uitgevoerd := Datum.nr ⟨1990, 3, 1⟩ }; let z : Bewindsopzegging := { gedaan := Datum.nr ⟨2025, 3, 2⟩ }; let per := some (Datum.nr ⟨2025, 4, 2⟩)
    b.opgezegdPer z .gemeenschappelijkBelang = none ∧ b.opgezegdPer z .voorToekomstigeOfLast = none ∧ b.opgezegdPer z .voorRechtspersoon = per ∧ { b with belang := { rechthebbende := true, ander := true } }.opgezegdPer z .voorRechtspersoon = none ∧
    { b with belang := { rechthebbende := true, gemeenschappelijk := true } }.opgezegdPer z .voorRechtspersoon = none ∧ { b with belang := { ander := true } }.opgezegdPer z .voorRechtspersoon = none ∧ { b with belang := { ander := true } }.opgezegdPer z .voorToekomstigeOfLast = per ∧
    b.opgezegdPer z .overig = none := by decide +kernel

/-! ## Een cadeau met gebreken (art. 7:183) -/

/-- Een gebrek aan het geschonkene, juridisch of feitelijk (art. 7:183). -/
@[artikel "7:183" 1, artikel "7:183" 2]
structure Schenkingsgebrek where
  bekendAanSchenker : Bool
  opgegeven : Bool := false
  /-- De begiftigde had het bij de aflevering kunnen ontdekken. -/
  teOntdekken : Bool := false
  bedrog : Bool := false
  /-- De schade aan het goed zelf, en andere schade, zoals letsel. -/
  schadeAanGoed : Nat := 0
  andereSchade : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:183: wat de schenker vergoedt. Alleen voor een verzwegen, bekend en niet te ontdekken gebrek; schade aan het goed zelf alleen bij bedrog. -/
@[artikel "7:183" 1, artikel "7:183" 2]
def Schenkingsgebrek.vergoeding (g : Schenkingsgebrek) : Nat := if g.bekendAanSchenker && !g.opgegeven && !g.teOntdekken then g.andereSchade + (if g.bedrog then g.schadeAanGoed else 0) else 0

/-- **Je mag een gekregen fiets wel in de bek kijken**: de gever betaalt alleen als hij wist dat de remmen kapot waren en dat verzweeg. De fiets zelf vergoedt hij ook dan niet, tenzij hij je bedroog. -/
theorem art7_183_fiets : let g : Schenkingsgebrek := { bekendAanSchenker := true, schadeAanGoed := 20000, andereSchade := 150000 }
    g.vergoeding = 150000 ∧ { g with bedrog := true }.vergoeding = 170000 ∧ { g with bekendAanSchenker := false }.vergoeding = 0 ∧ { g with opgegeven := true }.vergoeding = 0 ∧ { g with teOntdekken := true }.vergoeding = 0 := by decide

/-! ## Een ondankbare begiftigde (art. 7:184 en 7:185) -/

/-- Waarom de schenker zijn gift terug wil (art. 7:184). -/
@[artikel "7:184" 1, artikel "7:184" 2]
inductive Ondankbaarheid where
  /-- Lid 1 a: verzuim met een opgelegde verplichting; `nakomingTeVorderen`: de schenker of een derde kan nakoming vorderen. -/
  | plichtVerzuimd (inVerzuim nakomingTeVorderen : Bool)
  /-- Lid 1 b en lid 2: een opzettelijk misdrijf, ook poging, voorbereiding of deelneming, tegen de schenker of zijn naaste betrekkingen. -/
  | misdrijf (opzettelijk tegenSchenkerOfNaaste : Bool)
  /-- Lid 1 c: verzuim met een plicht uit wet of overeenkomst om aan het onderhoud van de schenker bij te dragen. -/
  | onderhoudVerzuimd (verplicht inVerzuim : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:184: is de schenking hierom vernietigbaar? Ook als zij al is uitgevoerd. -/
@[artikel "7:184" 1, artikel "7:184" 2]
def Ondankbaarheid.vernietigbaar : Ondankbaarheid → Bool
  | .plichtVerzuimd verzuim teVorderen => verzuim && !teVorderen
  | .misdrijf opzet tegen => opzet && tegen
  | .onderhoudVerzuimd plicht verzuim => plicht && verzuim

/-- De vernietiging wegens ondankbaarheid (art. 7:185). -/
@[artikel "7:185" 1, artikel "7:185" 2]
structure Ondankbaarheidsactie where
  grond : Ondankbaarheid
  /-- Lid 1: de dag waarop de schenker van het feit hoorde. -/
  bekend : Option Dag
  op : Dag
  /-- Lid 2: de schenker is overleden, de rechter spreekt de vernietiging uit, en het feit heeft zijn dood veroorzaakt. -/
  schenkerOverleden : Bool := false
  doorRechter : Bool := false
  dodelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:185: slaagt zij? Binnen een jaar, "te rekenen van de dag waarop" de schenker het hoorde. Leeskeuze: tot en met dezelfde datum een jaar later; anders dan bij "nadat" (art. 7:178) telt een schrikkeldag niet extra mee. Andere lezing: de dag waarop hij het hoorde, telt zelf al mee; dan is de laatste dag een dag eerder. Na zijn dood alleen via de rechter, en bij een misdrijf of verzuimd onderhoud alleen als hij daardoor stierf. -/
@[artikel "7:185" 1, artikel "7:185" 2]
def Ondankbaarheidsactie.slaagt (a : Ondankbaarheidsactie) : Bool :=
  a.grond.vernietigbaar && a.bekend.all (fun b => decide (a.op ≤ jarenLater b 1)) && (!a.schenkerOverleden || (a.doorRechter && (a.dodelijk || match a.grond with | .plichtVerzuimd .. => true | _ => false)))

/-- **Wie door zijn neef wordt bestolen, kan de geschonken auto een jaar lang terugvragen; zijn erfgenamen kunnen dat niet.** Alleen als de neef hem doodde, kunnen zij het via de rechter. -/
theorem art7_185_neef : let a : Ondankbaarheidsactie := { grond := .misdrijf true true, bekend := some (Datum.nr ⟨2026, 3, 2⟩), op := Datum.nr ⟨2027, 3, 2⟩ }
    a.slaagt = true ∧ { a with op := Datum.nr ⟨2027, 3, 3⟩ }.slaagt = false ∧ { a with bekend := none }.slaagt = true ∧ { a with schenkerOverleden := true, doorRechter := true }.slaagt = false ∧ { a with schenkerOverleden := true, doorRechter := true, dodelijk := true }.slaagt = true ∧ { a with schenkerOverleden := true, dodelijk := true }.slaagt = false ∧
    { a with grond := .plichtVerzuimd true false, schenkerOverleden := true, doorRechter := true }.slaagt = true ∧ { a with grond := .onderhoudVerzuimd true true, schenkerOverleden := true, doorRechter := true }.slaagt = false := by decide +kernel

/-- **Een misdrijf tegen een vreemde, een misdrijf zonder opzet en een plicht die gewoon kan worden afgedwongen, zijn geen grond.** Een opzettelijk misdrijf tegen de schenker of zijn naasten wel, hoe licht ook: ook opzettelijke belediging is een misdrijf (art. 266 Sr). -/
theorem art7_184_gronden : [Ondankbaarheid.plichtVerzuimd true true, .plichtVerzuimd false false, .misdrijf false true, .misdrijf true false, .onderhoudVerzuimd false true, .onderhoudVerzuimd true false].any (·.vernietigbaar) = false ∧
    [Ondankbaarheid.plichtVerzuimd true false, .misdrijf true true, .onderhoudVerzuimd true true].all (·.vernietigbaar) = true := by decide

/-! ## Andere giften, giften met een tegenprestatie en verzekeringen (art. 7:186–7:188) -/

/-- Wat voor gift het is (art. 7:186 lid 1, 7:187 en 7:188 lid 1). -/
@[artikel "7:186" 1, artikel "7:187" 1, artikel "7:187" 4, artikel "7:188" 1]
inductive Giftsoort where
  | schenking
  /-- Een andere gift, zoals een verkoop voor een vriendenprijs zonder dat er iets anders tegenover staat. -/ | andere
  /-- Art. 7:187: de begiftigde moet iets terugdoen, of de handeling is deels nakoming van een natuurlijke verbintenis (lid 4). -/ | metTegenprestatie
  /-- Art. 7:188: aanwijzing als begunstigde van een sommenverzekering. -/ | begunstiging
  deriving DecidableEq, Repr

/-- Art. 7:186 lid 1, 7:187 lid 1 en 7:188 lid 1: geldt dit artikel van de titel voor deze gift? `verzet`: de strekking van de bepaling en de aard van de handeling verzetten zich. -/
@[artikel "7:186" 1, artikel "7:187" 1, artikel "7:188" 1]
def Giftsoort.artikelGeldt (g : Giftsoort) (artikel : Nat) (verzet : Bool := false) : Bool := match g with
  | .schenking => true
  | .andere => !verzet
  | .metTegenprestatie => !verzet && artikel != 182
  | .begunstiging => !verzet && ![177, 179, 181, 182, 187].contains artikel

/-- Wat na het overlijden van de gever met een gift bij dode zonder de juiste akte gebeurt. -/
@[artikel "7:177" 1, artikel "7:187" 2]
inductive Doodsgiftlot where
  | blijft | vervalt | vernietigbaar
  /-- De rechter wijzigde de gevolgen in plaats van te vernietigen (art. 7:187 lid 2, slot). -/
  | gewijzigd
  deriving DecidableEq, Repr

/-- Wie de rechter vraagt de gevolgen te wijzigen (art. 7:187 lid 2, slot). -/
@[artikel "7:187" 2]
inductive Giftwijzigingsvrager where
  | erfgenaam | begiftigde
  /-- Bijvoorbeeld een schuldeiser. -/
  | ander
  deriving DecidableEq, Repr

/-- Hoe de vernietiging van een gift bij dode met tegenprestatie wordt voorkomen (art. 7:187 lid 2). -/
@[artikel "7:187" 2]
structure Giftredding where
  /-- Derde zin: de begiftigde zegt tijdig zoveel extra toe dat het geen gift meer is (art. 7:186 lid 2). -/
  aanvullendePrestatie : Bool := false
  /-- Slot: wie verlangt dat de rechter de gevolgen wijzigt; de rechter doet dat zo dat de handeling geen gift meer is. -/
  verlangdDoor : Option Giftwijzigingsvrager := none
  rechterWijzigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:177 lid 1, 7:187 lid 2 en 7:188 lid 1: het lot van een gift die pas na de dood wordt uitgevoerd. Bij een tegenprestatie vervalt zij niet, maar is zij vernietigbaar, tenzij `redding` dat voorkomt. -/
@[artikel "7:187" 2, artikel "7:188" 1]
def Giftsoort.lotBijDode (g : Giftsoort) (s : Doodsschenking) (redding : Giftredding := {}) : Doodsgiftlot :=
  if !g.artikelGeldt 177 || s.blijftBestaan then .blijft
  else if g != .metTegenprestatie then .vervalt
  else if redding.aanvullendePrestatie then .blijft
  else if redding.rechterWijzigt && (redding.verlangdDoor == some .erfgenaam || redding.verlangdDoor == some .begiftigde) then .gewijzigd
  else .vernietigbaar

/-- Art. 7:187 lid 2, tweede zin: gold de gift met tegenprestatie op dag `op`? "De vernietiging werkt terug tot het overlijden", dus wat daarvoor gold, blijft. -/
@[artikel "7:187" 2]
def art7_187_goldOp (verricht overleden : Dag) (vernietigdOp : Option Dag) (op : Dag) : Bool := decide (verricht ≤ op) && (vernietigdOp.isNone || decide (op < overleden))

/-- **Vernietigen de erfgenamen de goedkope verkoop, dan gold zij tot de dood van de gever wel.** Een gewone vernietiging veegt ook die tijd uit (art. 3:53 lid 1). -/
theorem art7_187_totOverlijden (v o e op : Dag) (h : v ≤ op) (ho : op < o) : art7_187_goldOp v o (some e) op = true ∧ art3_53_goldOp v (some e) op = false ∧ art7_187_goldOp v o (some e) o = false ∧ art7_187_goldOp v o none o = true ∧ art7_187_goldOp (op + 1) o none op = false := by
  simp [art7_187_goldOp, art3_53_goldOp, h, ho, Nat.not_succ_le_self, Nat.le_trans h (Nat.le_of_lt ho)]

/-- **Niet alleen de begiftigde, ook een erfgenaam kan de rechter vragen de deal aan te passen in plaats van te vernietigen**; een ander niet, en uit zichzelf doet de rechter het niet. Een gewone schenking is zo niet te redden. -/
theorem art7_187_rechterWijzigt (r : Giftredding) : let s : Doodsschenking := { akte := .geen }; let g := Giftsoort.metTegenprestatie
    g.lotBijDode s { verlangdDoor := some .erfgenaam, rechterWijzigt := true } = .gewijzigd ∧ g.lotBijDode s { verlangdDoor := some .begiftigde, rechterWijzigt := true } = .gewijzigd ∧ g.lotBijDode s { verlangdDoor := some .ander, rechterWijzigt := true } = .vernietigbaar ∧
    g.lotBijDode s { rechterWijzigt := true } = .vernietigbaar ∧ g.lotBijDode s { verlangdDoor := some .erfgenaam } = .vernietigbaar ∧ Giftsoort.schenking.lotBijDode s r = .vervalt := ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- **"Het huis is na mijn dood voor jou, voor de helft van de prijs" vervalt zonder notaris niet, maar is vernietigbaar**, en wie bijbetaalt tot het een gewone koop is, houdt het. Een begunstiging in een polis heeft geen akte nodig en kan gewoon na de dood worden aangenomen. -/
theorem art7_187_halvePrijs : let s : Doodsschenking := { akte := .geen }
    Giftsoort.schenking.lotBijDode s = .vervalt ∧ Giftsoort.andere.lotBijDode s = .vervalt ∧ Giftsoort.metTegenprestatie.lotBijDode s = .vernietigbaar ∧ Giftsoort.metTegenprestatie.lotBijDode s { aanvullendePrestatie := true } = .blijft ∧ Giftsoort.begunstiging.lotBijDode s = .blijft ∧ Giftsoort.schenking.lotBijDode { s with akte := .notarieel } = .blijft ∧
    [177, 178, 179, 180, 181, 182, 183, 184, 185, 187].filter Giftsoort.begunstiging.artikelGeldt = [178, 180, 183, 184, 185] ∧ [177, 178, 182, 184].filter Giftsoort.metTegenprestatie.artikelGeldt = [177, 178, 184] ∧ Giftsoort.andere.artikelGeldt 184 true = false ∧ Giftsoort.schenking.artikelGeldt 184 true = true ∧ Giftsoort.andere.artikelGeldt 182 = true := by decide

/-- Art. 7:187 lid 3: kan de begiftigde die iets terugdeed, de vernietiging van art. 7:178 voorkomen? Door het nadeel op te heffen, of doordat de rechter de gevolgen wijzigt (art. 3:54), zoals een legataris (art. 4:62 lid 4). -/
@[artikel "7:187" 3]
def Giftsoort.vernietigingAfwenden (g : Giftsoort) (a : Afwending) : Bool := art4_62_lid4_afwenden (g == .metTegenprestatie) a

/-- De verpleegkundige die het huis te goedkoop kocht, kan bijbetalen; wie het gewoon kreeg niet. -/
theorem art7_187_lid3_bijbetalen (a : Afwending) : Giftsoort.metTegenprestatie.vernietigingAfwenden { voorstel := some ⟨true, true⟩ } = true ∧ Giftsoort.metTegenprestatie.vernietigingAfwenden { wijzigingVerlangd := true, rechterWijzigt := true } = true ∧
    Giftsoort.metTegenprestatie.vernietigingAfwenden { voorstel := some ⟨false, true⟩ } = false ∧ Giftsoort.schenking.vernietigingAfwenden a = false := ⟨by decide, by decide, by decide, rfl⟩

/-- De aanwijzing van een begunstigde bij een sommenverzekering, zoals een levensverzekering (art. 7:188). -/
@[artikel "7:188" 1, artikel "7:188" 2, artikel "7:188" 3]
structure Begunstiging where
  /-- Lid 1: zij is aanvaard of kan worden aanvaard. -/
  aanvaardOfAanvaardbaar : Bool := true
  /-- Lid 1: zij gebeurt om een verbintenis na te komen, anders dan een uit schenking. -/
  nakomingAndereVerbintenis : Bool := false
  /-- Lid 2: de waarde van de rechten op uitkering. -/
  uitkering : Nat
  /-- Lid 2: het deel dat als gift geldt: `giftdeel` van de `geheel` delen. -/
  giftdeel : Nat := 1
  geheel : Nat := 1
  /-- Lid 3: wat de verzekeraar volgens wet of overeenkomst inhoudt, zoals belasting of achterstallige premie. -/
  ingehouden : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:188 lid 1: is zij een gift? -/
@[artikel "7:188" 1]
def Begunstiging.isGift (b : Begunstiging) : Bool := b.aanvaardOfAanvaardbaar && !b.nakomingAndereVerbintenis

/-- Art. 7:188 lid 2 en 3: de waarde van de gift: een evenredig deel van de uitkering, waarop de inhouding in de eerste plaats in mindering komt. -/
@[artikel "7:188" 2, artikel "7:188" 3]
def Begunstiging.waardeGift (b : Begunstiging) : Nat := if b.isGift then b.uitkering * b.giftdeel / b.geheel - b.ingehouden else 0

/-- Art. 7:188 met art. 4:66 lid 2: de begunstiging als gift van Boek 4, voor de legitieme en de inkorting. `prestatie`: de dag van de uitkering. -/
@[artikel "7:188" 1, artikel "7:188" 2, artikel "7:188" 3, artikel "4:66" 2]
def Begunstiging.alsGift (b : Begunstiging) (prestatie : Dag) : Gift := { vorm := .verzekering b.waardeGift, prestatie := prestatie }

/-- **Een kind kan zich niet laten onterven via een levensverzekering**: de uitkering aan de vriendin van € 100.000 telt mee voor de legitieme, hoe lang geleden de polis ook is gesloten (art. 4:65–4:67), en geldt als legaat (art. 4:126). -/
theorem art7_188_legitieme (d o : Dag) : let b : Begunstiging := { uitkering := 10000000 }
    b.waardeGift = 10000000 ∧ (b.alsGift d).inAanmerking o = true ∧ Boedel.legitimaireMassa { goederen := 2000000 } [b.alsGift d] o = 12000000 ∧ (GiftBijDode.verzekering b.isGift).alsLegaat true = true ∧ Giftvorm.waarde (b.alsGift d).vorm = b.waardeGift := by
  have h : (({ uitkering := 10000000 } : Begunstiging).alsGift d).inAanmerking o = true := by
    simp [Gift.inAanmerking, Begunstiging.alsGift, Giftvorm.naDeDood]
  have w : ({ uitkering := 10000000 } : Begunstiging).waardeGift = 10000000 := by decide +kernel
  refine ⟨w, h, ?_, by decide, by simp [Begunstiging.alsGift, Giftvorm.waarde]⟩
  simp only [Boedel.legitimaireMassa, List.filter, h]
  simp [Begunstiging.alsGift, Gift.waarde, Giftvorm.waarde, Giftvorm.ontoereikend, Giftkarakter.geenGift, w, Boedel.schuldenVan]

/-- **Dient de polis om een schuld of een pensioenplicht na te komen, dan is de uitkering geen gift.** Is zij voor de helft een gift en houdt de verzekeraar € 10.000 in, dan gaat die inhouding helemaal van de gift af. -/
theorem art7_188_inhouding : let b : Begunstiging := { uitkering := 10000000 }
    { b with nakomingAndereVerbintenis := true }.waardeGift = 0 ∧ { b with aanvaardOfAanvaardbaar := false }.waardeGift = 0 ∧ { b with geheel := 2, ingehouden := 1000000 }.waardeGift = 4000000 ∧ { b with geheel := 2 }.waardeGift = 5000000 ∧ { b with geheel := 2, ingehouden := 6000000 }.waardeGift = 0 ∧
    (GiftBijDode.verzekering ({ b with nakomingAndereVerbintenis := true } : Begunstiging).isGift).alsLegaat false = false := by decide

end Wetgeving.BurgerlijkWetboek
