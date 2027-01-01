import Wetgeving.Europa.VerordeningEIDAS.H01.Handtekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOproep

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 6: het geschrift en de opgave van gegevens (art. 7:654 en 7:655)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wijzigingen, schade, bedingen en benadeling (lid 3, laatste zin, en lid 4, 9 en 11) staan in `ArbeidOpgaveWijziging.lean`, met de lezingen hieronder. Het getuigschrift en vacatures (art. 7:656 en 7:657) staan in `ArbeidGetuigschrift.lean`. Bedragen in centen.

**Lezingen.**
1. *Week en maand (7:655 lid 3 en 10).* Zij tellen vanaf de dag na de aanvang of het verzoek, en de Algemene termijnenwet verlengt ze als zij in een weekend of op een feestdag eindigen. Andere lezing: de dag van aanvang telt mee.
   Voor welke overeenkomst is aangegaan (lid 6) noemt de wet geen eigen termijn; wij houden de maand aan. Andere lezing: dat moet al in de eerste opgave staan, na een week.
2. *Zoveel eerder als de overeenkomst eindigt (7:655 lid 3).* Dit hoort alleen bij de maand. Andere lezing: ook bij de week.
   Eindigt de overeenkomst voordat het werk begint, dan is er geen aanvang en dus geen termijn. Andere lezing: de gegevens moeten er dan toch zijn op de dag waarop zij eindigt.
3. *Buiten Nederland (7:655 lid 3, tweede zin).* Voor onderdeel k telt alleen "voor het vertrek", dus uiterlijk de dag ervoor. Andere lezing: ook de maand van de eerste zin.
4. *Niet hoofdzakelijk op een vaste plaats (7:655 lid 1 onder b).* Wie hoofdzakelijk op een vaste plaats werkt, valt er niet onder. Andere lezing: wie ook maar soms ergens anders werkt, werkt "niet op een vaste plaats".
5. *Opzegtermijnen (7:655 lid 1 onder g).* Staat de duur nog niet vast, dan komt alleen voor die duur de wijze van vaststellen in de plaats; de procedure moet er ook dan in staan. Andere lezing: de wijze van vaststellen vervangt het hele onderdeel.
6. *Vermeld in de overeenkomst (7:655 lid 2).* Een gegeven dat in de schriftelijke overeenkomst staat, telt vanaf de dag waarop die er is, ook bij een wijziging. Andere lezing: een wijziging moet altijd in een opgave staan, want lid 3 noemt alleen die vorm.
7. *Identiteit van de inlener (7:655 lid 1 onder p).* Wordt zij pas na de maand bekend, dan moet zij op die dag zelf worden opgegeven. Is zij eerder bekend, dan geldt de maand. Andere lezingen: dan loopt er opnieuw een maand; of "zodra" betekent altijd meteen, ook binnen de maand.
   Wordt zij pas na het einde van de overeenkomst bekend, dan hoeft zij niet meer te worden opgegeven. Andere lezing: dan alsnog.
8. *Wijziging van een wettelijk voorschrift (7:655 lid 3, slot).* "waarnaar is verwezen op grond van lid 2" hoort alleen bij de collectieve arbeidsovereenkomst en de regeling. Naar een wet in formele zin kan volgens lid 2 immers niet worden verwezen, want zij is geen regeling van een bestuursorgaan. Een wijziging van een wettelijk voorschrift
   hoeft dus nooit te worden opgegeven, ook niet als een bestuursorgaan het vaststelde. Andere lezing: de woorden horen bij alle drie, en dan geldt de uitzondering voor een wet in formele zin nooit. Richtlijn (EU) 2019/1152 koppelt de verwijzing ook aan de wet (art. 6 lid 2), maar staat zo'n verwijzing ook toe (art. 4 lid 3). Zie `BEVINDINGEN.md`.
9. *Andere overeenkomsten (7:655 lid 5).* Alleen lid 1 tot en met 4 en art. 7:654 zijn van overeenkomstige toepassing; de eisen aan een elektronische opgave van lid 7 en 8 en de overgangsregel dus niet. Andere lezing: wie elektronisch wil verstrekken, moet ook hier aan lid 7 en 8 voldoen. Lid 9 geldt wel, want een beding tegen lid 5 is
   "in strijd met dit artikel". Lid 11 niet, want dat beschermt "de werknemer" tegen "de werkgever", en lid 5 noemt het niet. Andere lezing: wie volgens lid 5 recht op een opgave heeft, mag daarvoor ook niet worden benadeeld.
   "tenzij deze overeenkomst wordt aangegaan in beroep of bedrijf" hoort alleen bij de tweede overeenkomst, en gaat over degene die het werk doet. Andere lezingen: het hoort ook bij de afspraak vooraf; of het gaat over elk van de partijen.
   Regelt een afspraak vooraf uitzendovereenkomsten, dan gaan onderdeel m en p over die overeenkomsten, en onderdeel o ook, want alleen een arbeidsovereenkomst kan een oproepovereenkomst zijn. Onderdeel e en n gaan over de duur van de afspraak zelf, want die wordt nu gesloten.
   Andere lezingen: de afspraak zelf is geen uitzend- of oproepovereenkomst, dus is het antwoord "nee"; of e en n gaan ook over de arbeidsovereenkomsten die nog komen.
10. *Weigeren (7:655 lid 4).* Wie te laat is, weigert nog niet; voor die schade blijft art. 6:74. Weigeren telt pas na de uiterste dag, en bij een wijziging na de dag waarop zij ingaat, ook als de werkgever haar eerder had kunnen melden. Andere lezingen: niet op tijd verstrekken is ook weigeren; of wie al eerder zegt dat hij niets zal geven, is meteen aansprakelijk.
11. *Bewijs bewaren (7:655 lid 7).* Dit hoort bij de elektronische opgave van de eerste zin. Andere lezing: ook bij een opgave op papier.
12. *Bestaande overeenkomsten (7:655 lid 10).* De overeenkomst "geldt" op 1 augustus 2022 als zij eerder is aangegaan en niet voor die dag is geëindigd, ook als het werk nog moest beginnen. Lid 10 vervangt alleen de termijnen voor de eerste opgave; een wijziging die op of na die dag ingaat, moet de werkgever uit zichzelf melden; een eerdere niet, want daarvoor is lid 10 er. Andere lezing: ook een
    wijziging alleen na een verzoek.
    Lid 10 geldt ook voor onderdeel k: een maand na het verzoek, ook als hij eerder vertrekt. Andere lezing: die gegevens moeten er toch voor het vertrek zijn. Een verzoek van voor 1 augustus 2022 telt niet, want toen was er nog geen recht. Andere lezing: dan loopt de maand vanaf die dag.
13. *Uren die niet goed zijn opgegeven (7:628b lid 2).* De werknemer kan alleen worden verplicht op dagen en uren die volgens art. 7:655 zijn verstrekt. Dat geldt ook bij een overeenkomst van voor 1 augustus 2022: de werkgever hoeft de uren dan pas na een verzoek op te geven, maar kan de werknemer zonder opgave ook niet verplichten. Andere lezingen: een mondelinge afspraak over de uren is ook genoeg; of bij zo'n oude overeenkomst geldt de grens pas na een verzoek.
14. *Sociale zekerheid (7:655 lid 1 onder s).* "voor zover de werkgever hiervoor verantwoordelijk is" hoort bij de instellingen en bij de bescherming. Andere lezing: bescherming die de werkgever aanbiedt, moet altijd worden vermeld.
15. *Opnieuw opgegeven (7:655 lid 3, slot).* Voor een wijziging telt het laatste stuk over dat gegeven: wie na een verwijzing naar de cao zelf een bedrag opgaf, ook een verkeerd bedrag of zonder handtekening, moet een wijziging weer melden. Kreeg de werknemer allebei op dezelfde dag, en gelden zij vanaf dezelfde dag, dan telt de verwijzing. Andere lezing: een verwijzing blijft gelden tot zij wordt ingetrokken, of tot er een goede opgave voor in de plaats komt.
16. *Wijziging voor de eerste opgave (7:655 lid 3).* "Wijziging in de gegevens" vraagt dat het gegeven al is verstrekt of al verstrekt had moeten zijn. Verandert het eerder, dan zet de werkgever het nieuwe gegeven in de eerste opgave, binnen de gewone termijn. Andere lezing: elke wijziging moet op de dag dat zij ingaat zijn opgegeven, ook als de eerste opgave nog niet hoefde.
17. *Een late eerste opgave (7:655 lid 3).* Een stuk moet kloppen met de toestand op de dag waarvoor het geldt. Wie pas na een wijziging voor het eerst iets opgeeft, geeft dus het nieuwe gegeven, en hoeft niet te noemen wat intussen niet meer nodig is. Andere lezing: ook het oude gegeven moet er dan nog in.
18. *Nieuwe overeenkomst (7:655 lid 3 en 5).* Wordt iemand zonder dienstverband werknemer, of een ondernemer iemand die onder lid 5 valt, dan is dat een nieuwe overeenkomst met een eigen opgave, en geen wijziging in de gegevens. Andere lezing: de oude overeenkomst loopt door en alleen de gewijzigde gegevens hoeven te worden opgegeven.

**Invoer.** Feiten over het werk, en of een tijdstip voorspelbaar is. De wet zegt niet of van art. 7:654 mag worden afgeweken; daarover staat hier niets. De Wet allocatie arbeidskrachten door intermediairs (onderdeel l) staat nog niet in Lean. Art. 7:692 (payroll) hoort bij een latere afdeling.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (verschuif)
open VerordeningEIDAS (Handtekening geavanceerdMet)

/-! ## Voor welke overeenkomsten (art. 7:655 lid 5) -/

/-- Een overeenkomst waarvoor een opgave nodig kan zijn. -/
@[artikel "7:655" 1, artikel "7:655" 5]
inductive Opgaveovereenkomst where
  /-- Een overeenkomst waarin iemand zich tot iets verbindt. `natuurlijkPersoon`: wie het werk doet, is een natuurlijk persoon; `inBeroepOfBedrijf`: hij gaat haar aan in beroep of bedrijf. -/
  | gewoon (c : Contract) (natuurlijkPersoon inBeroepOfBedrijf : Bool)
  /-- Een overeenkomst "die de voorwaarden regelt van een of meer arbeidsovereenkomsten die partijen zullen sluiten". `naOproep`: "indien na oproep arbeid wordt verricht". -/
  | vooraf (naOproep : Bool) (duur : Werkduur)
  deriving DecidableEq, Repr

/-- Een gewone arbeidsovereenkomst van deze duur. -/
def Opgaveovereenkomst.arbeid (duur : Werkduur) : Opgaveovereenkomst := .gewoon ⟨.werk .dienst true duur, .geld⟩ true false

/-- Is het een arbeidsovereenkomst? -/
@[artikel "7:655" 1, artikel "7:610" 1]
def Opgaveovereenkomst.arbeidsovereenkomst : Opgaveovereenkomst → Bool
  | .gewoon c _ _ => art7_610_arbeidsovereenkomst c
  | .vooraf .. => false

/-- Art. 7:655 lid 5: een van de twee andere overeenkomsten: de afspraak vooraf over werk na oproep, of werk door een natuurlijk persoon tegen beloning, "tenzij deze overeenkomst wordt aangegaan in beroep of bedrijf". -/
@[artikel "7:655" 5]
def Opgaveovereenkomst.onderLid5 : Opgaveovereenkomst → Bool
  | .vooraf naOproep _ => naOproep
  | .gewoon c mens bedrijf => !art7_610_arbeidsovereenkomst c && (match c.prestatie with | .werk .. => true | _ => false) && c.tegenprestatie != .geen && mens && !bedrijf

/-- Art. 7:655 lid 5 en 6: welke leden van art. 7:655 gelden voor deze overeenkomst (lezing 9)? -/
@[artikel "7:655" 5, artikel "7:655" 6]
def Opgaveovereenkomst.leden (o : Opgaveovereenkomst) : List Nat := if o.arbeidsovereenkomst then [1, 2, 3, 4, 7, 8, 9, 10, 11] else if o.onderLid5 then [1, 2, 3, 4, 5, 6, 9] else []

/-- De duur van de overeenkomst. -/
@[artikel "7:655" 1]
def Opgaveovereenkomst.duur : Opgaveovereenkomst → Werkduur
  | .vooraf _ d => d
  | .gewoon c _ _ => match c.prestatie with | .werk _ _ d => d | _ => .geen

/-- **Een oppas zonder dienstverband heeft ook recht op een opgave, een zzp'er met een eigen bedrijf niet**, en een vrijwilliger zonder beloning of een bv evenmin. Een raamafspraak over oproepen valt er ook onder. -/
theorem art7_655_lid5_wie : let o (t : Tegenprestatie) (mens bedrijf : Bool) := (Opgaveovereenkomst.gewoon ⟨.werk .dienst false .onbepaald, t⟩ mens bedrijf).leden; let lid5 := [1, 2, 3, 4, 5, 6, 9]
    o .geld true false = lid5 ∧ o .anders true false = lid5 ∧ o .geld true true = [] ∧ o .geld false false = [] ∧ o .geen true false = [] ∧ (Opgaveovereenkomst.vooraf true .onbepaald).leden = lid5 ∧ (Opgaveovereenkomst.vooraf false .onbepaald).leden = [] ∧
    (Opgaveovereenkomst.gewoon ⟨.zaakGeven, .geld⟩ true false).leden = [] ∧ (Opgaveovereenkomst.gewoon ⟨.werk .dienst true .bepaald, .geld⟩ true true).leden = [1, 2, 3, 4, 7, 8, 9, 10, 11] := by decide

/-! ## Het geschrift van de overeenkomst (art. 7:654) -/

/-- Wat er met de overeenkomst gebeurt. -/
@[artikel "7:654" 1, artikel "7:654" 2]
inductive Contractmoment where
  | aangaan | wijzigen
  /-- Iets anders, zoals een opzegging. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:654, met art. 7:655 lid 5, laatste zin: geldt het artikel voor dit geschrift? Alleen als de overeenkomst "schriftelijk wordt aangegaan of gewijzigd". -/
@[artikel "7:654" 1, artikel "7:654" 2, artikel "7:655" 5]
def art7_654_geldt (o : Opgaveovereenkomst) (m : Contractmoment) (schriftelijk : Bool) : Bool := (o.arbeidsovereenkomst || o.onderLid5) && m != .anders && schriftelijk

/-- Art. 7:654 lid 1: het bedrag dat de werkgever draagt: "de kosten van het geschrift en andere bijkomende kosten". -/
@[artikel "7:654" 1, artikel "7:655" 5]
def art7_654_lid1_werkgever (o : Opgaveovereenkomst) (m : Contractmoment) (schriftelijk : Bool) (geschrift bijkomend : Nat) : Nat := if art7_654_geldt o m schriftelijk then geschrift + bijkomend else 0

/-- Het afschrift dat de werknemer krijgt. -/
@[artikel "7:654" 2]
structure Contractafschrift where
  volledig : Bool := true
  ondertekendDoorWerkgever : Bool := true
  /-- Wat de werknemer ervoor moet betalen. -/
  prijs : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:654 lid 2: heeft de werkgever aan zijn plicht voldaan: "kosteloos een volledig, door hem ondertekend, afschrift"? `afschrift := none`: hij gaf er geen. -/
@[artikel "7:654" 2, artikel "7:655" 5]
def art7_654_lid2_voldaan (o : Opgaveovereenkomst) (m : Contractmoment) (schriftelijk : Bool) (afschrift : Option Contractafschrift) : Bool :=
  !art7_654_geldt o m schriftelijk || afschrift.any fun a => a.volledig && a.ondertekendDoorWerkgever && a.prijs == 0

/-- **De notaris, de vertaler en het papier zijn voor de werkgever, ook bij een wijziging.** Dat geldt ook voor de oppas zonder dienstverband, niet voor de zzp'er met een bedrijf. -/
theorem art7_654_lid1_kosten : let k (o : Opgaveovereenkomst) (m : Contractmoment) (s : Bool) := art7_654_lid1_werkgever o m s 20000 5000; let los (bedrijf : Bool) : Opgaveovereenkomst := .gewoon ⟨.werk .dienst false .bepaald, .geld⟩ true bedrijf
    k (.arbeid .bepaald) .aangaan true = 25000 ∧ k (.arbeid .bepaald) .wijzigen true = 25000 ∧ k (.arbeid .bepaald) .anders true = 0 ∧ k (.arbeid .bepaald) .aangaan false = 0 ∧ k (los false) .aangaan true = 25000 ∧ k (los true) .aangaan true = 0 ∧ k (.vooraf true .onbepaald) .aangaan true = 25000 := by decide

/-- **Gratis, volledig én ondertekend.** Een cent rekenen, een bladzijde weglaten of de handtekening vergeten is niet genoeg, en niets geven ook niet. Was er niets op papier gezet, dan is er niets te geven. -/
theorem art7_654_lid2_afschrift (v o : Bool) (p : Nat) (m : Contractmoment) : let g := art7_654_lid2_voldaan (.arbeid .onbepaald)
    (g .wijzigen true (some ⟨v, o, p⟩) = true ↔ v = true ∧ o = true ∧ p = 0) ∧ g .aangaan true none = false ∧ g m false none = true := by
  refine ⟨?_, by decide, by cases m <;> decide⟩
  simp [art7_654_lid2_voldaan, show art7_654_geldt (.arbeid .onbepaald) .wijzigen true = true from rfl, and_assoc]

/-! ## Welke gegevens (art. 7:655 lid 1 en 6) -/

/-- Waar de werknemer werkt (art. 7:655 lid 1 onder b). -/
@[artikel "7:655" 1]
inductive Werkplek where
  | vast
  /-- Hoofdzakelijk op een vaste plaats, soms ergens anders. -/
  | hoofdzakelijkVast
  | nietVast
  deriving DecidableEq, Repr

/-- De gegevens van art. 7:655 lid 1, per onderdeel, en die van lid 6. -/
@[artikel "7:655" 1, artikel "7:655" 6]
inductive Opgavegegeven where
  /-- a -/ | naam | woonplaats
  /-- b -/ | arbeidsplaats
  /-- b: "de vermelding dat de werknemer zijn arbeid op verschillende plaatsen verricht of vrij is zijn werkplek te bepalen". -/ | wisselendePlaats
  /-- c: functie of aard van de arbeid. -/ | functie
  /-- d -/ | indiensttreding
  /-- e: einddatum of duur. -/ | eindeOfDuur
  /-- f: vakantie en ander betaald verlof, of de berekening ervan. -/ | verlof
  /-- g: de procedure bij beëindiging, met de vereisten. -/ | opzegprocedure
  /-- g -/ | opzegtermijnen
  /-- g: hoe de opzegtermijnen worden vastgesteld. -/ | vaststellingOpzegtermijnen
  /-- h -/ | aanvangsloon | loonbestanddelen | wijzeEnFrequentieBetaling
  /-- h: bij loon naar de uitkomst van de arbeid. -/ | hoeveelheidArbeid | prijsPerStuk | tijdVoorUitvoering
  /-- i 1° -/ | normaleArbeidstijd
  /-- i 1°: arbeid buiten die tijd, en het loon daarvoor. -/ | arbeidBuitenNormaleTijd
  /-- i 1° -/ | wisselenVanDiensten
  /-- i 2° i -/ | variabeleTijdstippen | gewaarborgdeUren | loonBovenGewaarborgd
  /-- i 2° ii -/ | dagenEnUren
  /-- i 2° iii: de termijnen van art. 7:628b lid 3. -/ | oproeptermijnen
  /-- j -/ | pensioenregeling
  /-- k -/ | landEnDuur | huisvesting | socialeVerzekering | geldsoort | vergoedingen | terugkeer
  /-- l: cao, regeling, of arbeidsvoorwaarden volgens art. 8 of 8a van de Wet allocatie arbeidskrachten door intermediairs. -/ | toepasselijkeCao
  /-- m -/ | uitzendovereenkomst | payrollovereenkomst
  /-- n -/ | onbepaaldeTijd
  /-- o -/ | oproepovereenkomst
  /-- p -/ | inlener
  /-- q: duur en voorwaarden. -/ | proeftijd
  /-- r -/ | scholing
  /-- s -/ | instellingenSocialeZekerheid | beschermingSocialeZekerheid
  /-- Lid 6: "welke overeenkomst is aangegaan". -/ | soortOvereenkomst
  deriving DecidableEq, Repr

/-- Alle gegevens, op volgorde van de wet. -/
@[artikel "7:655" 1, artikel "7:655" 6]
def Opgavegegeven.alle : List Opgavegegeven :=
  [.naam, .woonplaats, .arbeidsplaats, .wisselendePlaats, .functie, .indiensttreding, .eindeOfDuur, .verlof, .opzegprocedure, .opzegtermijnen, .vaststellingOpzegtermijnen, .aanvangsloon, .loonbestanddelen, .wijzeEnFrequentieBetaling, .hoeveelheidArbeid, .prijsPerStuk,
    .tijdVoorUitvoering, .normaleArbeidstijd, .arbeidBuitenNormaleTijd, .wisselenVanDiensten, .variabeleTijdstippen, .gewaarborgdeUren, .loonBovenGewaarborgd, .dagenEnUren, .oproeptermijnen, .pensioenregeling, .landEnDuur, .huisvesting, .socialeVerzekering, .geldsoort,
    .vergoedingen, .terugkeer, .toepasselijkeCao, .uitzendovereenkomst, .payrollovereenkomst, .onbepaaldeTijd, .oproepovereenkomst, .inlener, .proeftijd, .scholing, .instellingenSocialeZekerheid, .beschermingSocialeZekerheid, .soortOvereenkomst]

/-- De letter van het onderdeel in lid 1; `none`: het gegeven van lid 6. -/
@[artikel "7:655" 1, artikel "7:655" 6]
def Opgavegegeven.letter : Opgavegegeven → Option Char
  | .naam | .woonplaats => some 'a'
  | .arbeidsplaats | .wisselendePlaats => some 'b'
  | .functie => some 'c'
  | .indiensttreding => some 'd'
  | .eindeOfDuur => some 'e'
  | .verlof => some 'f'
  | .opzegprocedure | .opzegtermijnen | .vaststellingOpzegtermijnen => some 'g'
  | .aanvangsloon | .loonbestanddelen | .wijzeEnFrequentieBetaling | .hoeveelheidArbeid | .prijsPerStuk | .tijdVoorUitvoering => some 'h'
  | .normaleArbeidstijd | .arbeidBuitenNormaleTijd | .wisselenVanDiensten | .variabeleTijdstippen | .gewaarborgdeUren | .loonBovenGewaarborgd | .dagenEnUren | .oproeptermijnen => some 'i'
  | .pensioenregeling => some 'j'
  | .landEnDuur | .huisvesting | .socialeVerzekering | .geldsoort | .vergoedingen | .terugkeer => some 'k'
  | .toepasselijkeCao => some 'l'
  | .uitzendovereenkomst | .payrollovereenkomst => some 'm'
  | .onbepaaldeTijd => some 'n'
  | .oproepovereenkomst => some 'o'
  | .inlener => some 'p'
  | .proeftijd => some 'q'
  | .scholing => some 'r'
  | .instellingenSocialeZekerheid | .beschermingSocialeZekerheid => some 's'
  | .soortOvereenkomst => none

/-- Een overeenkomst met alle feiten waarvan de opgave afhangt. -/
@[artikel "7:655" 1, artikel "7:655" 3, artikel "7:655" 10]
structure Opgavegeval where
  overeenkomst : Opgaveovereenkomst := .arbeid .onbepaald
  /-- De dag waarop de overeenkomst is aangegaan. -/
  aangegaan : Dag
  /-- De aanvang van de werkzaamheden. -/
  aanvang : Dag := aangegaan
  /-- De laatste dag van de overeenkomst. -/
  einde : Option Dag := none
  werkplek : Werkplek := .vast
  /-- g: de duur van de opzegtermijnen kan op het moment van de opgave worden aangegeven. -/
  opzegtermijnenBekend : Bool := true
  /-- h: "het loon afhankelijk is van de uitkomsten van de te verrichten arbeid". -/
  loonNaarUitkomst : Bool := false
  /-- i en o: `onvoorspelbaar` beslist tussen 1° en 2°. -/
  werktijd : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false }
  /-- i 1°: "in voorkomend geval". -/
  wisselendeDiensten : Bool := false
  /-- j: de werknemer "gaat deelnemen aan een pensioenregeling". -/
  pensioenregeling : Bool := false
  /-- k: hoeveel dagen achtereen hij buiten Nederland zal werken. -/
  dagenBuitenNederland : Nat := 0
  /-- k: de dag van vertrek. -/
  vertrek : Option Dag := none
  /-- l: er is een toepasselijke cao, regeling of arbeidsvoorwaarde. -/
  caoVanToepassing : Bool := false
  /-- m en p: hoe de werkgever hem bij een derde laat werken; bij een afspraak vooraf: volgens de arbeidsovereenkomsten die partijen zullen sluiten. -/
  terbeschikking : Option Terbeschikkingstelling := none
  /-- m: de uitzendovereenkomst is een payrollovereenkomst volgens art. 7:692. -/
  payroll : Bool := false
  /-- p: de dag waarop de identiteit van de inlener bekend is. -/
  inlenerBekendOp : Option Dag := none
  /-- q -/
  proeftijd : Bool := false
  /-- r: de werkgever biedt een recht op scholing. -/
  scholing : Bool := false
  /-- s: "voor zover de werkgever hiervoor verantwoordelijk is". -/
  verantwoordelijkSocialeZekerheid : Bool := false
  /-- s: de werkgever biedt bescherming op het gebied van sociale zekerheid aan. -/
  beschermingAangeboden : Bool := false
  /-- Lid 10: de dag van het verzoek van de werknemer. -/
  verzoek : Option Dag := none
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek art "7:692" voor Opgavegeval omdat "art. 7:655 lid 1 onder m: de payrollovereenkomst"

/-- Art. 7:655 lid 1 onder m en p: is het een uitzendovereenkomst? Bij een afspraak vooraf gaat het om de arbeidsovereenkomsten die zij regelt (lezing 9). -/
@[artikel "7:655" 1, artikel "7:690"]
def Opgavegeval.uitzend (g : Opgavegeval) : Bool := match g.overeenkomst with
  | .gewoon c _ _ => g.terbeschikking.any (art7_690_uitzendovereenkomst c)
  | .vooraf .. => g.terbeschikking.any (art7_690_uitzendovereenkomst ⟨.werk .dienst true .bepaald, .geld⟩)

/-- Art. 7:655 lid 1 en 6: moet dit gegeven worden opgegeven, gezien zijn eigen "indien" of "voor zover"? -/
@[artikel "7:655" 1, artikel "7:655" 6]
def Opgavegeval.nodig (g : Opgavegeval) (x : Opgavegegeven) : Bool := g.overeenkomst.leden.contains 1 && match x with
  | .wisselendePlaats => g.werkplek == .nietVast
  | .eindeOfDuur => g.overeenkomst.duur == .bepaald
  | .opzegtermijnen => g.opzegtermijnenBekend
  | .vaststellingOpzegtermijnen => !g.opzegtermijnenBekend
  | .hoeveelheidArbeid | .prijsPerStuk | .tijdVoorUitvoering => g.loonNaarUitkomst
  | .normaleArbeidstijd | .arbeidBuitenNormaleTijd => !g.werktijd.onvoorspelbaar
  | .wisselenVanDiensten => !g.werktijd.onvoorspelbaar && g.wisselendeDiensten
  | .variabeleTijdstippen | .gewaarborgdeUren | .loonBovenGewaarborgd | .dagenEnUren | .oproeptermijnen => g.werktijd.onvoorspelbaar
  | .landEnDuur | .huisvesting | .socialeVerzekering | .geldsoort | .vergoedingen | .terugkeer => decide (4 * 7 < g.dagenBuitenNederland)
  | .toepasselijkeCao => g.caoVanToepassing
  | .inlener => g.uitzend && g.inlenerBekendOp.isSome
  | .proeftijd => g.proeftijd
  | .scholing => g.scholing
  | .instellingenSocialeZekerheid => g.verantwoordelijkSocialeZekerheid
  | .beschermingSocialeZekerheid => g.verantwoordelijkSocialeZekerheid && g.beschermingAangeboden
  | .soortOvereenkomst => g.overeenkomst.leden.contains 6
  | .naam | .woonplaats | .arbeidsplaats | .functie | .indiensttreding | .verlof | .opzegprocedure | .aanvangsloon | .loonbestanddelen | .wijzeEnFrequentieBetaling | .pensioenregeling | .uitzendovereenkomst | .payrollovereenkomst | .onbepaaldeTijd | .oproepovereenkomst => true

/-- Het juiste antwoord op dag `op` bij een gegeven dat vraagt "of" iets zo is (onderdelen j, m, n en o); `none`: het gegeven vraagt iets anders. -/
@[artikel "7:655" 1]
def Opgavegeval.antwoord (g : Opgavegeval) (op : Dag) : Opgavegegeven → Option Bool
  | .pensioenregeling => some g.pensioenregeling
  | .uitzendovereenkomst => some g.uitzend
  | .payrollovereenkomst => some (g.uitzend && g.payroll)
  | .onbepaaldeTijd => some (g.overeenkomst.duur == .onbepaald)
  | .oproepovereenkomst => some (g.werktijd.oproep op)
  | _ => none

/-- Een vast contract zonder bijzonderheden, aangegaan op maandag 2 november 2026, de dag waarop het werk begint. -/
def voorbeeldopgave : Opgavegeval := { aangegaan := Datum.nr ⟨2026, 11, 2⟩ }

/-- De letters van de onderdelen die moeten worden opgegeven. -/
def Opgavegeval.letters (g : Opgavegeval) : List Char := ((Opgavegegeven.alle.filter g.nodig).filterMap (·.letter)).eraseDups

/-- **Elk onderdeel staat in de lijst, en er zijn er negentien, a tot en met s.** -/
theorem art7_655_lid1_volledig : (∀ x : Opgavegegeven, x ∈ Opgavegegeven.alle) ∧ (Opgavegegeven.alle.filterMap (·.letter)).eraseDups = "abcdefghijklmnopqrs".toList := by
  refine ⟨fun x => ?_, by decide +kernel⟩
  cases x <;> decide

/-- **Wat altijd moet, en wat alleen in een bijzonder geval.** Bij een gewoon vast contract zijn het a tot en met d, f tot en met j, m, n en o. Ook als het geen uitzend- of oproepcontract is, moet de werkgever dat zeggen. -/
theorem art7_655_lid1_altijd : let g := voorbeeldopgave; let l (g : Opgavegeval) := String.ofList g.letters
    l g = "abcdfghijmno" ∧ l { g with overeenkomst := .arbeid .bepaald } = "abcdefghijmno" ∧ l { g with caoVanToepassing := true } = "abcdfghijlmno" ∧ l { g with proeftijd := true } = "abcdfghijmnoq" ∧ l { g with scholing := true } = "abcdfghijmnor" ∧
    l { g with verantwoordelijkSocialeZekerheid := true } = "abcdfghijmnos" ∧ l { g with beschermingAangeboden := true } = "abcdfghijmno" ∧ l { g with overeenkomst := .gewoon ⟨.zaakGeven, .geld⟩ true false } = "" := by decide +kernel

/-- **Meer dan vier weken naar het buitenland**: bij precies 28 dagen is onderdeel k niet nodig, bij 29 wel, en dan alle zes de gegevens. -/
theorem art7_655_lid1_buitenland : let k (d : Nat) := Opgavegegeven.alle.filter fun x => x.letter == some 'k' && { voorbeeldopgave with dagenBuitenNederland := d }.nodig x
    k 28 = [] ∧ k 29 = [.landEnDuur, .huisvesting, .socialeVerzekering, .geldsoort, .vergoedingen, .terugkeer] := by decide +kernel

/-- **Voorspelbare en onvoorspelbare werktijden vragen andere gegevens, nooit allebei** (onder i). Bij onvoorspelbare tijden hoort ook op welke dagen en uren de werknemer kan worden verplicht. Het rooster van wisselende diensten hoort alleen bij voorspelbare tijden. -/
theorem art7_655_lid1_werktijd : let i (o w : Bool) := Opgavegegeven.alle.filter fun x => x.letter == some 'i' && { voorbeeldopgave with werktijd := { onvoorspelbaar := o }, wisselendeDiensten := w }.nodig x
    i false false = [.normaleArbeidstijd, .arbeidBuitenNormaleTijd] ∧ i false true = [.normaleArbeidstijd, .arbeidBuitenNormaleTijd, .wisselenVanDiensten] ∧
    (∀ w, i true w = [.variabeleTijdstippen, .gewaarborgdeUren, .loonBovenGewaarborgd, .dagenEnUren, .oproeptermijnen]) := by decide +kernel

/-- **De overige voorwaarden binnen een onderdeel.** Wisselende werkplek alleen als er geen hoofdzakelijk vaste plaats is (lezing 4); prijs per stuk alleen bij stukloon; de wijze van vaststellen alleen in plaats van de opzegtermijnen (lezing 5); bescherming alleen als zij wordt aangeboden. -/
theorem art7_655_lid1_binnenOnderdeel : let g := voorbeeldopgave; let n (g : Opgavegeval) (c : Char) := Opgavegegeven.alle.filter fun x => x.letter == some c && g.nodig x
    n { g with werkplek := .hoofdzakelijkVast } 'b' = [.arbeidsplaats] ∧ n { g with werkplek := .nietVast } 'b' = [.arbeidsplaats, .wisselendePlaats] ∧ n g 'h' = [.aanvangsloon, .loonbestanddelen, .wijzeEnFrequentieBetaling] ∧
    n { g with loonNaarUitkomst := true } 'h' = [.aanvangsloon, .loonbestanddelen, .wijzeEnFrequentieBetaling, .hoeveelheidArbeid, .prijsPerStuk, .tijdVoorUitvoering] ∧ n g 'g' = [.opzegprocedure, .opzegtermijnen] ∧
    n { g with opzegtermijnenBekend := false } 'g' = [.opzegprocedure, .vaststellingOpzegtermijnen] ∧ n { g with verantwoordelijkSocialeZekerheid := true, beschermingAangeboden := true } 's' = [.instellingenSocialeZekerheid, .beschermingSocialeZekerheid] := by decide +kernel

/-- **Wie zonder dienstverband werkt, moet ook horen welke overeenkomst het is** (lid 6); een werknemer hoeft dat niet apart te horen. -/
theorem art7_655_lid6_soort : let g (o : Opgaveovereenkomst) := { voorbeeldopgave with overeenkomst := o }.nodig .soortOvereenkomst
    g (.gewoon ⟨.werk .dienst false .onbepaald, .geld⟩ true false) = true ∧ g (.vooraf true .onbepaald) = true ∧ g (.arbeid .onbepaald) = false ∧ g (.gewoon ⟨.werk .dienst false .onbepaald, .geld⟩ true true) = false := by decide

/-- **Regelt een raamafspraak uitzendwerk op oproep, dan moet de opgave dat zeggen, met de inlener zodra die bekend is** (lid 5 met lid 1 onder m en p). Zonder terbeschikkingstelling is het antwoord "nee". -/
theorem art7_655_lid5_uitzendraam : let g : Opgavegeval := { voorbeeldopgave with overeenkomst := .vooraf true .onbepaald, terbeschikking := some ⟨true, true, true⟩, payroll := true, inlenerBekendOp := some 1 }
    g.antwoord 1 .uitzendovereenkomst = some true ∧ g.antwoord 1 .payrollovereenkomst = some true ∧ g.nodig .inlener = true ∧ { g with terbeschikking := none }.antwoord 1 .uitzendovereenkomst = some false ∧ { g with payroll := false }.antwoord 1 .payrollovereenkomst = some false ∧ { g with terbeschikking := none }.antwoord 1 .payrollovereenkomst = some false ∧ { g with terbeschikking := none }.nodig .inlener = false := by decide

/-- **Bij een raamafspraak telt voor "vast of tijdelijk" de afspraak zelf, en voor "oproep" het werk dat volgt** (lid 5 met lid 1 onder e, n en o; lezing 9). Voor een raam van een jaar moet de einddatum erin, ook al staat nog niet vast hoe lang elke arbeidsovereenkomst duurt. -/
theorem art7_655_lid5_raamvragen : let g (d : Werkduur) (w : Werktijdafspraak) : Opgavegeval := { voorbeeldopgave with overeenkomst := .vooraf true d, werktijd := w }
    (g .bepaald {}).nodig .eindeOfDuur = true ∧ (g .onbepaald {}).nodig .eindeOfDuur = false ∧ (g .onbepaald {}).antwoord 1 .onbepaaldeTijd = some true ∧ (g .bepaald {}).antwoord 1 .onbepaaldeTijd = some false ∧
    (g .bepaald {}).antwoord 1 .oproepovereenkomst = some true ∧ (g .bepaald { uren := .eenAantal (.dagen 7) false }).antwoord 1 .oproepovereenkomst = some false := by decide

/-! ## Hoe: op papier, elektronisch of elders (art. 7:655 lid 2, 3, 7 en 8) -/

/-- De vorm van een opgave. -/
@[artikel "7:655" 1, artikel "7:655" 3, artikel "7:655" 7, artikel "7:655" 8]
inductive Gegevensvorm where
  | mondeling
  | papier (ondertekendDoorWerkgever : Bool)
  /-- `handtekening`: die van de werkgever, als hij haar zette; `opTeSlaan`, `afTeDrukken` en `laterToegankelijk`: lid 7; `ingestemd`: de werknemer stemde uitdrukkelijk in (lid 8). -/
  | elektronisch (handtekening : Option Handtekening) (opTeSlaan afTeDrukken laterToegankelijk ingestemd : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:655 lid 1, 3, 7 en 8: is de vorm goed op dag `op`? Op papier is de handtekening van de werkgever nodig, elektronisch een gekwalificeerde volgens de eIDAS-verordening. `lid7en8`: gelden die leden voor deze overeenkomst? Opslaan, toegang en instemming gaan zoals bij de loonstrook (art. 7:626 lid 3 en 4);
afdrukken komt daar hier bij. -/
@[artikel "7:655" 1, artikel "7:655" 3, artikel "7:655" 7, artikel "7:655" 8]
def Gegevensvorm.voldoet (v : Gegevensvorm) (op : Dag) (lid7en8 : Bool := true) : Bool := match v with
  | .mondeling => false
  | .papier ondertekend => ondertekend
  | .elektronisch h opslaan afdrukken toegang ingestemd => h.any (·.gekwalificeerd (Kalender.datumVan op)) && (!lid7en8 || ((Opgavevorm.elektronisch opslaan toegang ingestemd).elektronischGoed && afdrukken))

/-- Een gekwalificeerde handtekening van nu. -/
def voorbeeldhandtekening : Handtekening := geavanceerdMet .bijlageII .bijlageI

/-- **Een ingescande krabbel onder een mail is niet genoeg**: elektronisch moet de handtekening gekwalificeerd zijn, op de dag van de opgave. Een oud certificaat telt dus tot en met 21 mei 2026. Op papier is een gewone handtekening genoeg. -/
theorem art7_655_lid3_handtekening : let e (h : Option Handtekening) (op : Datum) := (Gegevensvorm.elektronisch h true true true true).voldoet op.nr
    e (some voorbeeldhandtekening) ⟨2026, 11, 2⟩ = true ∧ e none ⟨2026, 11, 2⟩ = false ∧ e (some (geavanceerdMet .ander .geenOfAnder)) ⟨2026, 11, 2⟩ = false ∧ e (some (geavanceerdMet .bijlageII .richtlijn1999)) ⟨2026, 5, 21⟩ = true ∧ e (some (geavanceerdMet .bijlageII .richtlijn1999)) ⟨2026, 5, 22⟩ = false ∧
    (Gegevensvorm.papier true).voldoet 1 = true ∧ (Gegevensvorm.papier false).voldoet 1 = false ∧ Gegevensvorm.mondeling.voldoet 1 = false := by decide +kernel

/-- **Opslaan, afdrukken, later kunnen lezen en instemmen: alle vier** (lid 7 en 8). De loonstrook hoeft niet te kunnen worden afgedrukt (art. 7:626 lid 3). Buiten het dienstverband gelden deze eisen in onze lezing niet (lezing 9), de handtekening wel. -/
theorem art7_655_lid7_lid8 (s a t i : Bool) : let v := Gegevensvorm.elektronisch (some voorbeeldhandtekening) s a t i; let op := Datum.nr ⟨2026, 11, 2⟩
    v.voldoet op = (s && a && t && i) ∧ (Opgavevorm.elektronisch s t i).voldoet = (s && t && i) ∧ v.voldoet op false = true ∧ (Gegevensvorm.elektronisch none s a t i).voldoet op false = false := by
  cases s <;> cases a <;> cases t <;> cases i <;> decide +kernel

/-- Art. 7:655 lid 7, tweede zin: heeft de werkgever voldaan aan zijn plicht om "een bewijs van overdracht of ontvangst" te bewaren? Alleen bij een elektronische opgave aan een werknemer (lezing 11). -/
@[artikel "7:655" 7]
def art7_655_lid7_bewijsBewaard (o : Opgaveovereenkomst) (v : Gegevensvorm) (overdracht ontvangst : Bool) : Bool := !o.leden.contains 7 || (match v with | .elektronisch .. => overdracht || ontvangst | _ => true)

/-- **Een bewijs van overdracht of een van ontvangst, een van de twee is genoeg**, maar zonder is de werkgever in gebreke, hoe goed de opgave ook is. -/
theorem art7_655_lid7_bewijs (h : Option Handtekening) (s a t i x y : Bool) : let b (v : Gegevensvorm) := art7_655_lid7_bewijsBewaard (.arbeid .onbepaald) v
    b (.elektronisch h s a t i) x y = (x || y) ∧ b (.papier true) false false = true ∧ art7_655_lid7_bewijsBewaard (.vooraf true .onbepaald) (.elektronisch h s a t i) false false = true := ⟨rfl, rfl, rfl⟩

/-- De onderdelen die achterwege kunnen blijven als zij in de schriftelijke overeenkomst staan: "a tot en met j, n, o en p". -/
@[artikel "7:655" 2]
def art7_655_lid2_uitOvereenkomst : List Char := "abcdefghijnop".toList

/-- De onderdelen waarvoor een verwijzing naar een cao of regeling genoeg kan zijn: "f tot en met i, k en q tot en met s". -/
@[artikel "7:655" 2]
def art7_655_lid2_doorVerwijzing : List Char := "fghikqrs".toList

/-- Waar de werknemer een gegeven kan vinden. -/
@[artikel "7:655" 1, artikel "7:655" 2]
inductive Gegevensplaats where
  | opgave (vorm : Gegevensvorm)
  /-- In de overeenkomst. -/
  | overeenkomst (schriftelijk : Bool)
  /-- In de opgave staat alleen een verwijzing naar een cao of een regeling door of namens een bestuursorgaan. `toepasselijk`: die geldt voor hem; `staatDaar`: het gegeven is daarin vermeld. Naar welke cao of regeling wordt verwezen, staat er niet bij: dit model gaat ervan uit dat een wijziging uit dezelfde bron komt. -/
  | verwijzing (vorm : Gegevensvorm) (toepasselijk staatDaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:655 lid 2: is het gegeven `x` op deze plaats goed opgegeven? -/
@[artikel "7:655" 1, artikel "7:655" 2]
def Gegevensplaats.genoeg (v : Gegevensplaats) (o : Opgaveovereenkomst) (op : Dag) (x : Opgavegegeven) : Bool := match v with
  | .opgave vorm => vorm.voldoet op (o.leden.contains 7)
  | .overeenkomst schriftelijk => schriftelijk && x.letter.any art7_655_lid2_uitOvereenkomst.contains
  | .verwijzing vorm toepasselijk staatDaar => vorm.voldoet op (o.leden.contains 7) && toepasselijk && staatDaar && x.letter.any art7_655_lid2_doorVerwijzing.contains

/-- **Wat ergens anders mag staan dan in de opgave zelf.** Loon, verlof, opzegging en werktijden (f tot en met i) mogen in het schriftelijke contract staan of via een verwijzing in de cao. Partijen, werkplek, functie, data, pensioen, vaste baan, oproep en inlener (a tot en met e, j, n, o en p) alleen in het contract; buitenland, proeftijd, scholing
en sociale zekerheid (k, q, r en s) alleen via de cao. Welke cao geldt (l) en of het uitzenden of payroll is (m), moet altijd in de opgave zelf, net als het gegeven van lid 6. De verwijzing moet in een goede opgave staan, en de cao moet gelden en het gegeven noemen. -/
theorem art7_655_lid2_reeksen : let via (v : Gegevensplaats) := String.ofList ((Opgavegegeven.alle.filter (v.genoeg (.arbeid .onbepaald) 1)).filterMap (·.letter)).eraseDups
    via (.overeenkomst true) = "abcdefghijnop" ∧ via (.overeenkomst false) = "" ∧ via (.verwijzing (.papier true) true true) = "fghikqrs" ∧ via (.verwijzing (.papier true) false true) = "" ∧ via (.verwijzing (.papier true) true false) = "" ∧ via (.verwijzing (.papier false) true true) = "" ∧
    via (.opgave (.papier true)) = "abcdefghijklmnopqrs" ∧ (Gegevensplaats.overeenkomst true).genoeg (.vooraf true .onbepaald) 1 .soortOvereenkomst = false ∧ (Gegevensplaats.opgave (.papier true)).genoeg (.vooraf true .onbepaald) 1 .soortOvereenkomst = true ∧ (Gegevensplaats.verwijzing (.papier true) true true).genoeg (.vooraf true .onbepaald) 1 .soortOvereenkomst = false := by decide +kernel

/-! ## Wanneer (art. 7:655 lid 3 en 10) -/

/-- De onderdelen die binnen een week moeten: "a tot en met e, h, i en q". -/
@[artikel "7:655" 3]
def art7_655_lid3_week : List Char := "abcdehiq".toList

/-- De laatste dag van een maand na dag `d`, verlengd volgens de Algemene termijnenwet. -/
@[artikel "7:655" 3, artikel "7:655" 10]
def maandNa (d : Dag) : Dag := verschuif (termijnEindeMaanden d 1)

/-- Lid 10: de Wet implementatie EU-richtlijn transparante en voorspelbare arbeidsvoorwaarden (Stb. 2022, 277) trad in werking op 1 augustus 2022. -/
@[artikel "7:655" 10]
def art7_655_lid10_inwerking : Dag := Datum.nr ⟨2022, 8, 1⟩

/-- Art. 7:655 lid 10: gold deze arbeidsovereenkomst al toen de wet in werking trad (lezing 12)? -/
@[artikel "7:655" 10]
def Opgavegeval.bestaand (g : Opgavegeval) : Bool := g.overeenkomst.leden.contains 10 && decide (g.aangegaan < art7_655_lid10_inwerking) && g.einde.all (art7_655_lid10_inwerking ≤ ·)

/-- Art. 7:655 lid 3 en 10: de uiterste dag voor gegeven `x`; `none`: er is geen uiterste dag, want de werknemer vroeg er niet om (lid 10), er is nog geen dag van vertrek, of de overeenkomst eindigde voordat het werk begon (lezing 2) of de inlener bekend was (lezing 7). -/
@[artikel "7:655" 3, artikel "7:655" 10]
def Opgavegeval.uiterlijk (g : Opgavegeval) (x : Opgavegegeven) : Option Dag :=
  let basis := if g.bestaand then (g.verzoek.filter (art7_655_lid10_inwerking ≤ ·)).map maandNa
    else if g.einde.any (· < g.aanvang) then none
    else if x.letter == some 'k' then g.vertrek.map (· - 1)
    else if x.letter.any art7_655_lid3_week.contains then some (verschuif (g.aanvang + 7))
    else some (g.einde.elim (maandNa g.aanvang) (min (maandNa g.aanvang)))
  if x == .inlener then (if g.inlenerBekendOp.any fun b => g.einde.any (· < b) then none else basis.map (max (g.inlenerBekendOp.getD 0))) else basis

/-- **Een week voor het belangrijkste, een maand voor de rest.** Begint iemand op maandag 2 november 2026, dan is het uiterlijk maandag 9 november en woensdag 2 december. Eindigt het contract op 20 november, dan moet de rest uiterlijk die dag; eindigt het al op 6 november, dan houdt het eerste in onze lezing zijn week. -/
theorem art7_655_lid3_termijnen : let g (e : Option Datum) := { voorbeeldopgave with einde := e.map Datum.nr }; let u (e : Option Datum) (x : Opgavegegeven) := ((g e).uiterlijk x).map Kalender.datumVan
    ((Opgavegegeven.alle.filter fun x => (g none).uiterlijk x == some (Datum.nr ⟨2026, 11, 9⟩)).filterMap (·.letter)).eraseDups = "abcdehiq".toList ∧ u none .aanvangsloon = some ⟨2026, 11, 9⟩ ∧ u none .verlof = some ⟨2026, 12, 2⟩ ∧
    u (some ⟨2026, 11, 20⟩) .verlof = some ⟨2026, 11, 20⟩ ∧ u (some ⟨2026, 12, 3⟩) .verlof = some ⟨2026, 12, 2⟩ ∧ u (some ⟨2026, 11, 6⟩) .verlof = some ⟨2026, 11, 6⟩ ∧ u (some ⟨2026, 11, 6⟩) .aanvangsloon = some ⟨2026, 11, 9⟩ := by decide +kernel

/-- **Weekend, feestdag en korte maanden.** Wie op zaterdag 5 december 2026 begint, krijgt zijn loongegevens uiterlijk maandag 14 december. Een maand na 28 februari 2027 is 31 maart, en na 31 januari 2027 (28 februari is een zondag) maandag 1 maart. Welke overeenkomst is aangegaan (lid 6), moet er binnen een maand zijn (lezing 1). -/
theorem art7_655_lid3_kalender : let u (a : Datum) (x : Opgavegegeven) := (({ aangegaan := a.nr } : Opgavegeval).uiterlijk x).map Kalender.datumVan
    u ⟨2026, 12, 5⟩ .aanvangsloon = some ⟨2026, 12, 14⟩ ∧ u ⟨2026, 11, 2⟩ .soortOvereenkomst = some ⟨2026, 12, 2⟩ ∧ u ⟨2027, 2, 28⟩ .verlof = some ⟨2027, 3, 31⟩ ∧ u ⟨2027, 1, 31⟩ .verlof = some ⟨2027, 3, 1⟩ := by decide +kernel

/-- **Wat over het buitenland gaat, moet er voor het vertrek zijn**, al is dat de dag na het begin. De naam van de inlener moet er zijn zodra die bekend is, en hoeft niet eerder dan na een maand. -/
theorem art7_655_lid3_vertrekEnInlener : let g := voorbeeldopgave; let d := g.aanvang; let i (b : Dag) := { g with terbeschikking := some ⟨true, true, true⟩, inlenerBekendOp := some b }
    { g with vertrek := some (d + 1), dagenBuitenNederland := 60 }.uiterlijk .huisvesting = some d ∧ { g with vertrek := some (d + 90), dagenBuitenNederland := 60 }.uiterlijk .huisvesting = some (d + 89) ∧ (i d).uiterlijk .inlener = some (d + 30) ∧ (i (d + 50)).uiterlijk .inlener = some (d + 50) ∧
    (i d).nodig .inlener = true ∧ { i d with inlenerBekendOp := none }.nodig .inlener = false ∧ { i d with terbeschikking := some ⟨true, true, false⟩ }.nodig .inlener = false := by decide +kernel

/-- **Wie op 1 augustus 2022 al in dienst was, krijgt de gegevens pas als hij erom vraagt**, en dan binnen een maand. Aangegaan op 31 juli 2022 is oud, op 1 augustus nieuw. Eindigde het contract op 31 juli, dan gold het niet meer. Voor een overeenkomst buiten het dienstverband is er geen overgangsregel. -/
theorem art7_655_lid10_overgang : let g (a : Datum) (v : Option Datum) : Opgavegeval := { aangegaan := a.nr, verzoek := v.map Datum.nr }; let u (g : Opgavegeval) := (g.uiterlijk .aanvangsloon).map Kalender.datumVan
    u (g ⟨2022, 7, 31⟩ none) = none ∧ u (g ⟨2022, 7, 31⟩ (some ⟨2026, 11, 2⟩)) = some ⟨2026, 12, 2⟩ ∧ u (g ⟨2022, 8, 1⟩ none) = some ⟨2022, 8, 8⟩ ∧ { g ⟨2022, 7, 1⟩ none with einde := some (Datum.nr ⟨2022, 7, 31⟩) }.bestaand = false ∧
    { g ⟨2022, 7, 1⟩ none with einde := some (Datum.nr ⟨2022, 8, 1⟩) }.bestaand = true ∧ { g ⟨2022, 7, 1⟩ none with overeenkomst := .vooraf true .onbepaald }.bestaand = false := by decide +kernel

/-- **Wordt de inlener pas na het einde bekend, dan hoeft zijn naam niet meer te worden opgegeven** (lezing 7); op de laatste dag nog wel. -/
theorem art7_655_lid3_inlenerNaEinde : let d := voorbeeldopgave.aanvang; let u (b : Dag) := { voorbeeldopgave with einde := some (d + 60), terbeschikking := some ⟨true, true, true⟩, inlenerBekendOp := some b }.uiterlijk .inlener
    u (d + 60) = some (d + 60) ∧ u (d + 61) = none ∧ u (d + 5) = some (d + 30) := by decide +kernel

/-- **De gevallen aan de rand.** Eindigt het contract voor de eerste werkdag, dan is er geen termijn; eindigt het op die dag, dan wel. Bij een contract van voor 1 augustus 2022 telt alleen een verzoek vanaf die dag, en dat geldt ook voor de gegevens over het buitenland (lezing 12). -/
theorem art7_655_lid3_lid10_randen : let d := Datum.nr ⟨2026, 11, 2⟩; let g (e : Dag) : Opgavegeval := { voorbeeldopgave with aangegaan := d - 30, einde := some e }
    let oud (v : Datum) : Opgavegeval := { aangegaan := Datum.nr ⟨2020, 1, 1⟩, verzoek := some v.nr, dagenBuitenNederland := 60, vertrek := some (Datum.nr ⟨2022, 8, 10⟩) }
    (g (d - 1)).uiterlijk .verlof = none ∧ (g (d - 1)).uiterlijk .functie = none ∧ (g d).uiterlijk .verlof = some d ∧ (oud ⟨2022, 7, 31⟩).uiterlijk .verlof = none ∧ (oud ⟨2022, 8, 1⟩).uiterlijk .verlof = some (Datum.nr ⟨2022, 9, 1⟩) ∧ (oud ⟨2022, 8, 1⟩).uiterlijk .huisvesting = some (Datum.nr ⟨2022, 9, 1⟩) := by decide +kernel

/-! ## Wat er is verstrekt (art. 7:655 lid 1 tot en met 4) -/

/-- Iets waarin de werknemer gegevens kon lezen: een opgave, een verwijzing daarin, of de overeenkomst. -/
@[artikel "7:655" 1, artikel "7:655" 2, artikel "7:655" 3]
structure Opgavestuk where
  /-- De dag waarop hij het kreeg. -/
  op : Dag
  waar : Gegevensplaats := .opgave (.papier true)
  gegevens : List Opgavegegeven := Opgavegegeven.alle
  /-- Gegevens die er staan, maar niet kloppen. -/
  onjuist : List Opgavegegeven := []
  /-- Wat er staat bij een gegeven dat vraagt "of" iets zo is. Is het niet het juiste antwoord, dan klopt het gegeven niet. Staat een gegeven hier niet, dan klopt het, tenzij het bij `onjuist` staat. -/
  antwoorden : List (Opgavegegeven × Bool) := []
  /-- Onderdeel i, 2°, ii: de dagen en uren waarop de werknemer kan worden verplicht. Staat er geen enkele, dan is dat gegeven niet opgegeven. -/
  vensters : List Referentievenster := []
  /-- Vanaf welke dag geldt wat er staat, bij een wijziging die vooraf wordt gemeld. -/
  vanaf : Dag := op
  deriving DecidableEq, Repr

/-- Staat gegeven `x` verkeerd in dit stuk? Het moet kloppen op de dag waarvoor het geldt, en niet eerder dan bij de aanvang van het werk. -/
@[artikel "7:655" 4]
def Opgavestuk.fout (s : Opgavestuk) (g : Opgavegeval) (x : Opgavegegeven) : Bool := s.gegevens.contains x && (s.onjuist.contains x || s.antwoorden.any fun (y, b) => y == x && (g.antwoord (max s.vanaf g.aanvang) y).any (· != b))

/-- Noemt dit stuk gegeven `x`, goed of fout? Iets wat alleen is gezegd, is geen stuk. Zonder een enkele dag of uur zijn de dagen en uren niet genoemd. -/
@[artikel "7:655" 1, artikel "7:655" 3]
def Opgavestuk.noemt (s : Opgavestuk) (x : Opgavegegeven) : Bool := s.gegevens.contains x && (x != .dagenEnUren || !s.vensters.isEmpty) && match s.waar with
  | .overeenkomst schriftelijk => schriftelijk
  | .opgave vorm | .verwijzing vorm _ _ => vorm != .mondeling

/-- Geeft dit stuk gegeven `x` goed op? -/
@[artikel "7:655" 1, artikel "7:655" 2]
def Opgavestuk.geeft (s : Opgavestuk) (g : Opgavegeval) (x : Opgavegegeven) : Bool := s.noemt x && !s.fout g x && s.waar.genoeg g.overeenkomst s.op x

/-- De laatste stukken tot en met dag `dag` die meetellen: eerst beslist vanaf welke dag een stuk geldt, en bij dezelfde dag wanneer de werknemer het kreeg. Is ook dat gelijk, dan zijn het er meer. De volgorde in de lijst doet er niet toe. -/
@[artikel "7:655" 1, artikel "7:655" 3]
def laatsteStukken (stukken : List Opgavestuk) (dag : Dag) (telt : Opgavestuk → Bool) : List Opgavestuk :=
  let k := stukken.filter fun s => decide (s.op ≤ dag) && decide (s.vanaf ≤ dag) && telt s
  k.filter fun s => k.all fun t => decide (t.vanaf < s.vanaf) || (t.vanaf == s.vanaf && decide (t.op ≤ s.op))

/-- Waaruit een wijziging voortvloeit. -/
@[artikel "7:655" 3]
inductive Wijzigingsbron where
  /-- Een wet in formele zin. -/
  | wet
  /-- Een regeling door of namens een bestuursorgaan. `wettelijkVoorschrift`: zij is zelf een wettelijk voorschrift, zoals een ministeriële regeling. -/
  | regeling (wettelijkVoorschrift : Bool)
  | cao
  /-- Iets anders, zoals een nieuwe afspraak. -/
  | anders
  deriving DecidableEq, Repr

/-- Een wijziging in een van de gegevens. -/
@[artikel "7:655" 3]
structure Gegevenswijziging where
  gegeven : Opgavegegeven
  /-- Alle feiten na de wijziging; gaan er meer wijzigingen op dezelfde dag in, dan na al die wijzigingen. -/
  na : Opgavegeval
  /-- "de dag waarop de wijziging van kracht wordt" -/
  ingang : Dag
  /-- De eerste dag waarop de werkgever haar kon verstrekken ("zo snel mogelijk"). -/
  mogelijkOp : Dag := ingang
  bron : Wijzigingsbron := .anders
  deriving DecidableEq, Repr

/-- Een overeenkomst in de loop van de tijd: de feiten bij het begin, de wijzigingen en alles wat de werknemer kreeg. Een nieuwe overeenkomst heeft een eigen verloop (lezing 18). -/
@[artikel "7:655" 1, artikel "7:655" 3]
structure Opgaveverloop where
  begin_ : Opgavegeval
  wijzigingen : List Gegevenswijziging := []
  /-- Alle stukken, ook die over een wijziging, in welke volgorde ook. -/
  stukken : List Opgavestuk := []
  deriving DecidableEq, Repr

/-- De wijzigingen in de gegevens. Gelden erna andere leden van art. 7:655, dan is er een nieuwe overeenkomst, en telt de wijziging hier niet mee (lezing 18). -/
@[artikel "7:655" 3, artikel "7:655" 5]
def Opgaveverloop.echteWijzigingen (v : Opgaveverloop) : List Gegevenswijziging := v.wijzigingen.filter fun w => w.na.overeenkomst.leden == v.begin_.overeenkomst.leden

/-- De feiten zoals zij op dag `dag` zijn. -/
@[artikel "7:655" 3]
def Opgaveverloop.toestand (v : Opgaveverloop) (dag : Dag) : Opgavegeval :=
  (v.echteWijzigingen.foldl (fun (l : Dag × Opgavegeval) w => if w.ingang ≤ dag && decide (l.1 ≤ w.ingang) then (w.ingang, w.na) else l) (0, v.begin_)).2

/-- **Een wijziging geldt vanaf de dag zelf waarop zij ingaat**, en tot de volgende, in welke volgorde zij ook in de lijst staan. -/
theorem Opgaveverloop.toestand_grens : let g (n : Nat) := { voorbeeldopgave with dagenBuitenNederland := n }; let w (dag n : Nat) : Gegevenswijziging := { gegeven := .landEnDuur, na := g n, ingang := dag }; let t (l : List Gegevenswijziging) (dag : Dag) := (({ begin_ := g 1, wijzigingen := l } : Opgaveverloop).toestand dag).dagenBuitenNederland
    [9, 10, 19, 20].map (t [w 10 2, w 20 3]) = [1, 2, 2, 3] ∧ [9, 10, 19, 20].map (t [w 20 3, w 10 2]) = [1, 2, 2, 3] := by decide

/-- De feiten waarmee dit stuk moet kloppen: die van de dag waarvoor het geldt (lezing 17). Dat kan ook voor de aanvang van het werk zijn. -/
@[artikel "7:655" 3, artikel "7:655" 4]
def Opgaveverloop.bij (v : Opgaveverloop) (s : Opgavestuk) : Opgavegeval := v.toestand s.vanaf

/-- Art. 7:655 lid 3: moest gegeven `x` voor dag `nu` voor het eerst zijn opgegeven? Van elke toestand telt de uiterste dag als zij dan geldt (lezing 16). Lag die al voor de wijziging, zoals bij een vervroegd vertrek, dan is het te laat vanaf de wijziging, maar alleen als het gegeven daarvoor ook al nodig was. -/
@[artikel "7:655" 1, artikel "7:655" 3, artikel "7:655" 10]
def Opgaveverloop.verstreken (v : Opgaveverloop) (nu : Dag) (x : Opgavegegeven) : Bool :=
  ((0, v.begin_) :: v.echteWijzigingen.map fun w => (w.ingang, w.na)).any fun (ingang, g) => g.nodig x && (g.uiterlijk x).any fun u =>
    decide (max ingang u < nu) && v.toestand (max ingang u) == g && (decide (ingang ≤ u) || (v.toestand (ingang - 1)).nodig x)

/-- Art. 7:655 lid 1 tot en met 3: welke gegevens had de werknemer op dag `nu` voor het eerst al moeten hebben, maar heeft hij niet? Wat op dag `nu` niet meer nodig is, telt niet (lezing 17). -/
@[artikel "7:655" 1, artikel "7:655" 2, artikel "7:655" 3, artikel "7:655" 10]
def Opgaveverloop.tekort (v : Opgaveverloop) (nu : Dag) : List Opgavegegeven :=
  Opgavegegeven.alle.filter fun x => v.verstreken nu x && (v.toestand nu).nodig x && !v.stukken.any fun s => decide (s.op ≤ nu) && decide (s.vanaf ≤ max nu v.begin_.aanvang) && s.geeft (v.bij s) x

/-- Geeft dit stuk alle gegevens die nodig zijn op de dag waarvoor het geldt? -/
@[artikel "7:655" 1, artikel "7:655" 3]
def Opgaveverloop.volledig (v : Opgaveverloop) (s : Opgavestuk) : Bool := Opgavegegeven.alle.all fun x => !(v.bij s).nodig x || s.geeft (v.bij s) x

/-- Weet de werknemer door dit stuk hoe het met gegeven `x` staat? Het geeft `x` goed op, of het is een volledige opgave zonder `x`, omdat `x` niet meer nodig is. Wie goed opgeeft dat de overeenkomst voor onbepaalde tijd geldt, zegt daarmee ook dat de einddatum vervalt. Een onvolledig stuk kan ook zeggen dat `x` vervalt; neem `x` dan op in `gegevens`. Voor de dagen en uren kan dat niet. -/
@[artikel "7:655" 3]
def Opgaveverloop.meldt (v : Opgaveverloop) (s : Opgavestuk) (x : Opgavegegeven) : Bool :=
  s.geeft (v.bij s) x || (!(v.bij s).nodig x && (v.volledig s || (x == .eindeOfDuur && s.geeft (v.bij s) .onbepaaldeTijd)))

/-- Hetzelfde zonder wijzigingen. -/
@[artikel "7:655" 1, artikel "7:655" 2, artikel "7:655" 3]
def Opgavegeval.tekort (g : Opgavegeval) (stukken : List Opgavestuk) (nu : Dag) : List Opgavegegeven := ({ begin_ := g, stukken := stukken } : Opgaveverloop).tekort nu

/-- **Met een volledig schriftelijk contract is een opgave bijna overbodig, maar niet helemaal**: of het een uitzend- of payrollcontract is, moet er nog bij. Een mondeling contract helpt niet. Zonder iets is de werkgever na een week in gebreke met een deel, na een maand met alles. -/
theorem art7_655_lid1_tekort : let g := voorbeeldopgave; let d := g.aanvang; let n (s : List Opgavestuk) (dag : Dag) := String.ofList ((g.tekort s (d + dag)).filterMap (·.letter)).eraseDups
    n [] 7 = "" ∧ n [] 8 = "abcdhi" ∧ n [] 30 = "abcdhi" ∧ n [] 31 = "abcdfghijmno" ∧ n [{ op := d, waar := .overeenkomst true }] 31 = "m" ∧ n [{ op := d, waar := .overeenkomst false }] 31 = "abcdfghijmno" ∧
    n [{ op := d, waar := .overeenkomst true }, { op := d + 30, gegevens := [.uitzendovereenkomst, .payrollovereenkomst] }] 31 = "" ∧ n [{ op := d + 9 }] 8 = "abcdhi" ∧ n [{ op := d + 9 }] 9 = "" := by decide +kernel

/-- **Een verkeerd antwoord is geen opgave.** Staat er dat een nulurencontract geen oproepovereenkomst is, of dat een tijdelijk contract vast is, dan heeft de werknemer dat gegeven nog niet, tot een later stuk het herstelt. -/
theorem art7_655_lid1_verkeerd : let g := { voorbeeldopgave with werktijd := {}, overeenkomst := .arbeid .bepaald }; let d := g.aanvang; let s (x : Opgavegegeven) (b : Bool) : Opgavestuk := { op := d, antwoorden := [(x, b)] }
    g.tekort [s .oproepovereenkomst false] (d + 31) = [.oproepovereenkomst] ∧ g.tekort [s .oproepovereenkomst true] (d + 31) = [] ∧ g.tekort [s .onbepaaldeTijd true] (d + 31) = [.onbepaaldeTijd] ∧ g.tekort [s .onbepaaldeTijd true, { op := d + 31 }] (d + 31) = [] ∧
    g.tekort [{ op := d, onjuist := [.functie] }] (d + 8) = [.functie] ∧ (s .functie false).fout g .functie = false ∧ g.tekort [s .uitzendovereenkomst true] (d + 31) = [.uitzendovereenkomst] ∧ g.tekort [s .pensioenregeling true] (d + 31) = [.pensioenregeling] ∧ { g with pensioenregeling := true }.tekort [s .pensioenregeling true] (d + 31) = [] ∧
    { g with terbeschikking := some ⟨true, true, true⟩, payroll := true }.tekort [s .payrollovereenkomst false] (d + 31) = [.payrollovereenkomst] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
