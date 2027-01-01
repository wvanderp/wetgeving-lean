import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfgenamen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Legaten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Vereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevolgenOvereenkomst
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangSchulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Schadeverzekering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Schenking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.VerzekeringUitkering

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 3, paragraaf 1: sommenverzekering, algemeen (art. 7:964–7:974)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Voor de levensverzekering (7:975 en verder): `Sommenpolis.gerechtigden` zegt aan wie de uitkering toekomt, `Derdenaanwijzing.positie` hoe een aangewezen derde ervoor staat, `Derdenaanwijzing.aanvaardOp` en `onherroepelijkOp` vanaf wanneer hij vaststaat,
`Polisbedrag` welke bedragen een uitkering zijn en `art7_972_mag` wanneer de verzekeringnemer toestemming nodig heeft.

**Geen regel.** Art. 7:964 laat toe dat een algemene maatregel van bestuur verzekeringen aanwijst. Of dat is gebeurd en binnen welke grenzen, is invoer.

**Lezingen.**
1. *Onverschillig (7:964).* Een verzekering die strekt tot vergoeding van schade (7:944), is geen sommenverzekering, ook niet als de schade geen vermogensschade is. Zo'n verzekering past letterlijk in geen van beide omschrijvingen, al kent 7:925 lid 1 alleen die twee.
2. *De maand van 7:966 lid 2.* Zij begint na de dag waarop de aanwijzing de verzekeraar bereikte. Eindigt zij in een weekend of op een feestdag, dan loopt zij door tot en met de eerstvolgende werkdag (Algemene termijnenwet art. 1). De afwijzing moet de
   verzekeringnemer dan hebben bereikt (3:37 lid 3).
3. *Afwijzen door de verzekeraar (7:966 lid 2).* Alleen "een aanwijzing of een wijziging daarvan", dus geen herroeping en geen bewind. De afwijzing werkt vanaf de dag waarop zij aankomt, ook als de derde al had aanvaard.
4. *"Of" (7:967 lid 1).* De aanwijzing vervalt alleen als de begunstigde overlijdt terwijl nog geen van beide is gebeurd: niet aanvaard én niet opeisbaar. Andere lezing: zij vervalt al als een van beide ontbreekt; dan hielp aanvaarden niet.
5. *Dezelfde dag.* Aanvaarding op de dag van de herroeping gaat voor, zoals bij 6:253, en aanvaarding op de dag van het overlijden telt nog. Werd de uitkering opeisbaar op de dag waarop de begunstigde stierf, dan beslist de volgorde van overlijden.
6. *Naam en hoedanigheid (7:967 lid 3).* "steeds" sluit het tegenbewijs van lid 2 uit, ook als de begunstigde zowel bij naam als in hoedanigheid is aangeduid.
7. *Kinderen (7:967 lid 6).* "bij plaatsvervulling": de staken delen gelijk en binnen een staak ook (4:12 lid 2). Het lid noemt de verdeling niet.
8. *Geen gevolg (7:967 lid 8).* De verzekeringnemer komt pas in beeld als geen enkele aanwijzing van een derde gevolg heeft. Valt één van twee derden weg, dan houdt de ander het recht. Een derde die alleen beperkt gerechtigde is, laat het hoofdrecht bij de verzekeringnemer.
9. *Herroepen met toestemming (7:968 met 7:972).* Een onherroepelijke aanwijzing kan wel worden herroepen als de begunstigde daarin schriftelijk toestemt. Andere lezing: ook dan niet, en moet hij afstand doen (7:969 lid 3).
10. *Te vroeg aanvaard (7:969 lid 1).* De vorm wordt beoordeeld op de dag waarop de verklaring de verzekeraar bereikt. Een mondelinge aanvaarding van vóór het overlijden van de verzekerde wordt daarna niet alsnog geldig. Komt de toestemming later dan de aanvaarding, dan telt de dag
    van de laatste.
11. *Afwijzen na aanvaarding (7:969 lid 2 en 3).* Wie al heeft aanvaard, kan niet meer afwijzen en moet afstand doen. Na afstand heeft zijn aanwijzing geen gevolg meer.
12. *Afstand (7:969 lid 3).* Afstand van een vorderingsrecht vraagt een overeenkomst met de verzekeraar of een aanbod om niet dat hij niet onverwijld afwijst (6:160).
13. *Uitgesloten van rechten (7:973).* De aanwijzing van zo iemand heeft geen gevolg; het recht gaat naar de anderen, en zijn die er niet, naar de verzekeringnemer. De tekst zegt alleen dat hij er zelf geen rechten aan ontleent.
14. *Vormvoorschriften (7:974).* Dat woord hoort bij 7:966 lid 1 en 7:969 lid 1, tweede zin; van 7:972 en 7:973 kan helemaal niet worden afgeweken. Andere lezing: het hoort ook bij 7:972; 7:973 heeft geen vormvoorschrift.

**Invoer.** Open normen zoals "onredelijk … bemoeilijken" en "een andere bedoeling", en de feiten met hun dag. Personen zijn genummerd.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (verschuif)

/-! ## Wat sommenverzekering is (art. 7:964 en 7:965) -/

/-- Art. 7:964, eerste zin: bij sommenverzekering is het "onverschillig … of en in hoeverre met de uitkering schade wordt vergoed". Zij strekt dus niet tot vergoeding van schade (lezing 1). -/
@[artikel "7:964", artikel "7:944"]
def Verzekeringsstrekking.isSommenverzekering (s : Verzekeringsstrekking) : Bool := !s.totVergoeding

/-- **Geen verzekering is tegelijk schade- en sommenverzekering, en wat 7:964 een sommenverzekering noemt, is het ook volgens 7:925 en 7:944.** Andersom klopt dat niet: een verzekering die alleen ergernis vergoedt, strekt wel tot vergoeding maar niet van vermogensschade, en past dus
letterlijk in geen van beide omschrijvingen. -/
theorem art7_964_en_944 (s : Verzekeringsstrekking) (a : Option Bool) : (s.isSchadeverzekering && s.isSommenverzekering) = false ∧ (s.isSommenverzekering = true → s.soort a = .sommen) ∧ ({ totVergoeding := false } : Verzekeringsstrekking).isSommenverzekering = true ∧
    (let ergernis : Verzekeringsstrekking := { post := .overigNadeel }; ergernis.isSchadeverzekering = false ∧ ergernis.isSommenverzekering = false ∧ ergernis.soort none = .sommen) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩ <;> cases h : s.totVergoeding <;> simp [Verzekeringsstrekking.isSommenverzekering, Verzekeringsstrekking.isSchadeverzekering, Verzekeringsstrekking.soort, h]

/-- De aanwijzing van een soort verzekering bij algemene maatregel van bestuur (art. 7:964, tweede zin). -/
@[artikel "7:964"]
structure Sommenaanwijzing where
  /-- Valt deze verzekering binnen de grenzen van de maatregel? `none`: hij stelt er geen; dat hoeft alleen "zonodig". -/
  binnenGrenzen : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:964, tweede zin: is deze verzekering toegelaten? Een sommenverzekering "slechts" als persoonsverzekering (7:925 lid 2) of als zij is aangewezen, binnen de grenzen van die aanwijzing. Het artikel beperkt schadeverzekering niet. Welk gevolg een niet toegelaten verzekering heeft, zegt het niet. -/
@[artikel "7:964", artikel "7:925" 2]
def art7_964_toegelaten (v : Verzekering) (aanwijzing : Option Sommenaanwijzing) : Bool := v.soort != .sommen || v.persoonsverzekering || aanwijzing.any fun a => a.binnenGrenzen.getD true

/-- **Een vast bedrag bij overlijden of ziekte mag men verzekeren, een vast bedrag als het regent op een bruiloft alleen als een maatregel van bestuur dat toelaat.** -/
theorem art7_964_persoon (a : Option Sommenaanwijzing) : let regen : Verzekering := { soort := .sommen }
    art7_964_toegelaten { soort := .sommen, levenOfGezondheid := true } a = true ∧ art7_964_toegelaten regen none = false ∧ art7_964_toegelaten regen (some {}) = true ∧ art7_964_toegelaten regen (some { binnenGrenzen := some true }) = true ∧
    art7_964_toegelaten regen (some { binnenGrenzen := some false }) = false ∧ art7_964_toegelaten { soort := .schade } a = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een bedrag dat de verzekeraar uit een sommenverzekering verschuldigd kan zijn (art. 7:965, tweede zin). -/
@[artikel "7:965"]
inductive Polisbedrag where
  /-- Het bedrag waarvoor is verzekerd. -/
  | verzekerdeSom
  /-- Art. 7:978 lid 1: de afkoopwaarde na afkoop door de verzekeringnemer. -/
  | afkoop
  /-- Art. 7:978 lid 2: na premievrij voortzetten. -/
  | premievrijVoortgezet
  /-- Art. 7:979: een belening. -/
  | belening
  /-- Art. 7:980 lid 2: nadat betaling van vervolgpremie is uitgebleven. -/
  | naUitblijvenPremie
  /-- Art. 7:981: na overlijden door een uitgesloten oorzaak. -/
  | uitgeslotenOorzaak
  /-- Art. 7:983: na niet nakomen van de mededelingsplicht. -/
  | naVerzwijging
  deriving DecidableEq, Repr

/-- Art. 7:965, tweede zin: is dit bedrag een uitkering? "de bedragen, bedoeld in de artikelen 978 lid 2, 980 lid 2, 981 en 983" horen erbij. Art. 7:978 lid 1 en 7:979 staan er niet bij. -/
@[artikel "7:965"]
def Polisbedrag.isUitkering : Polisbedrag → Bool
  | .verzekerdeSom | .premievrijVoortgezet | .naUitblijvenPremie | .uitgeslotenOorzaak | .naVerzwijging => true
  | .afkoop | .belening => false

/-- **Wie zijn polis afkoopt of beleent, ontvangt geen uitkering; wat na verzwijging of een uitgesloten oorzaak nog wordt betaald, is dat wel.** -/
theorem art7_965_uitkering : [Polisbedrag.verzekerdeSom, .afkoop, .premievrijVoortgezet, .belening, .naUitblijvenPremie, .uitgeslotenOorzaak, .naVerzwijging].map (·.isUitkering) = [true, false, true, false, true, true, true] := rfl

/-! ## Aanwijzen, wijzigen en herroepen (art. 7:966 lid 1 en 2) -/

/-- Een verklaring van de verzekeringnemer of een begunstigde over de polis (art. 7:966 lid 1 en 7:969). -/
@[artikel "7:966" 1, artikel "7:969" 1, artikel "7:969" 2]
structure Polisverklaring where
  vorm : Verklaringsvorm := .schriftelijk
  /-- Zij is tot de verzekeraar gericht, en niet alleen tot de andere betrokkene. -/
  aanVerzekeraar : Bool := true
  bezorging : Bezorging
  deriving DecidableEq, Repr

/-- De dag waarop de verklaring werkt; `none`: niet. Zij moet tot de verzekeraar zijn gericht en hem hebben bereikt (3:37 lid 3). `schriftelijk`: die vorm is vereist (3:37 lid 2). -/
@[artikel "7:966" 1, artikel "7:969" 1, artikel "7:969" 2, artikel "3:37" 2, artikel "3:37" 3]
def Polisverklaring.werktOp (v : Polisverklaring) (schriftelijk : Bool) : Option Dag := if v.aanVerzekeraar && v.vorm.voldoet schriftelijk then v.bezorging.werktOp else none

/-- Een brief aan de verzekeraar die op dag `d` aankomt. -/
def Polisverklaring.brief (d : Dag) : Polisverklaring := { bezorging := { bereikt := some d, zouBereikt := d } }

/-- Een telefoontje met de verzekeraar op dag `d`. -/
def Polisverklaring.telefoon (d : Dag) : Polisverklaring := { Polisverklaring.brief d with vorm := .mondeling }

/-- **Een briefje aan de begunstigde zelf, een telefoontje of een brief die zoekraakt, wijst niemand aan.** -/
theorem art7_966_lid1_schriftelijk (d : Dag) : let b := Polisverklaring.brief d
    b.werktOp true = some d ∧ (Polisverklaring.telefoon d).werktOp true = none ∧ (Polisverklaring.telefoon d).werktOp false = some d ∧ { b with aanVerzekeraar := false }.werktOp true = none ∧ { b with aanVerzekeraar := false }.werktOp false = none ∧
    { b with bezorging := { bereikt := none, zouBereikt := d } }.werktOp true = none ∧ { b with vorm := .exploit }.werktOp true = some d := by
  simp [Polisverklaring.brief, Polisverklaring.telefoon, Polisverklaring.werktOp, Verklaringsvorm.voldoet, Bezorging.werktOp]

/-- Wat de verzekeringnemer door een schriftelijke mededeling kan doen (art. 7:966 lid 1). -/
@[artikel "7:966" 1]
inductive Begunstigingsbeschikking where
  /-- a: zichzelf of derden als begunstigde aanwijzen. -/
  | aanwijzen
  /-- b: het recht op uitkering onder bewind stellen. -/
  | bewindInstellen
  /-- c: een aanwijzing wijzigen. -/
  | aanwijzingWijzigen
  /-- c: een aanwijzing herroepen. -/
  | aanwijzingHerroepen
  /-- c: een bewind wijzigen. -/
  | bewindWijzigen
  /-- c: een bewind herroepen. -/
  | bewindHerroepen
  deriving DecidableEq, Repr

/-- Art. 7:966 lid 2, eerste zin: ziet het recht van de verzekeraar om af te wijzen op deze beschikking? Alleen op "een aanwijzing of een wijziging daarvan" (lezing 3). -/
@[artikel "7:966" 2]
def Begunstigingsbeschikking.afwijsbaar : Begunstigingsbeschikking → Bool
  | .aanwijzen | .aanwijzingWijzigen => true
  | .aanwijzingHerroepen | .bewindInstellen | .bewindWijzigen | .bewindHerroepen => false

/-- Art. 7:966 lid 2, tweede zin: de laatste dag waarop de afwijzing de verzekeringnemer kan bereiken, als de aanwijzing of wijziging op dag `d` werkte: "binnen een maand na" (lezing 2). -/
@[artikel "7:966" 2]
def art7_966_lid2_laatsteDag (d : Dag) : Dag := verschuif (termijnEindeMaanden d 1)

/-- Art. 7:966 lid 2: de dag waarop de verzekeraar de beschikking, die op dag `d` werkte, heeft afgewezen; `none`: dat is niet gelukt. Alleen als zij de nakoming "onredelijk zou bemoeilijken", en met een mededeling volgens 7:933 die de verzekeringnemer binnen de maand bereikt. -/
@[artikel "7:966" 2, artikel "7:933" 1]
def Begunstigingsbeschikking.afgewezenOp (b : Begunstigingsbeschikking) (d : Dag) (onredelijkBemoeilijkt : Bool) (afwijzing : Option Verzekeraarsmededeling) : Option Dag :=
  if b.afwijsbaar && onredelijkBemoeilijkt then (afwijzing.bind (·.werktOp)).filter fun w => decide (d ≤ w) && decide (w ≤ art7_966_lid2_laatsteDag d) else none

/-- **Wijst iemand op 15 januari 2026 zijn dertig achterneven aan, dan moet de afwijzing er uiterlijk maandag 16 februari zijn.** De maand eindigt op een zondag. Een aanwijzing die alleen lastig is, kan de verzekeraar niet afwijzen, een herroeping of een bewind nooit, en bellen is niet genoeg. -/
theorem art7_966_lid2_maand : let d := Datum.nr ⟨2026, 1, 15⟩; let brief (e : Datum) := some (Verzekeraarsmededeling.brief e.nr); let af (b : Begunstigingsbeschikking) (e : Datum) := b.afgewezenOp d true (brief e)
    af .aanwijzen ⟨2026, 2, 16⟩ = some (Datum.nr ⟨2026, 2, 16⟩) ∧ af .aanwijzen ⟨2026, 2, 17⟩ = none ∧ af .aanwijzen ⟨2026, 1, 15⟩ = some d ∧ af .aanwijzen ⟨2026, 1, 14⟩ = none ∧ af .aanwijzingWijzigen ⟨2026, 2, 2⟩ = some (Datum.nr ⟨2026, 2, 2⟩) ∧
    [Begunstigingsbeschikking.aanwijzingHerroepen, .bewindInstellen, .bewindWijzigen, .bewindHerroepen].map (af · ⟨2026, 2, 2⟩) = [none, none, none, none] ∧
    Begunstigingsbeschikking.aanwijzen.afgewezenOp d false (brief ⟨2026, 2, 2⟩) = none ∧ Begunstigingsbeschikking.aanwijzen.afgewezenOp d true none = none ∧
    Begunstigingsbeschikking.aanwijzen.afgewezenOp d true (some { Verzekeraarsmededeling.brief (Datum.nr ⟨2026, 2, 2⟩) with vorm := .mondeling }) = none := by decide +kernel

/-! ## Hoofdgerechtigde, zekerheid en aflossing (art. 7:966 lid 1 onder a en lid 4) -/

/-- Waartoe iemand als hoofdgerechtigde is aangewezen (art. 7:966 lid 4). -/
@[artikel "7:966" 4]
inductive Begunstigingsdoel where
  /-- Hij krijgt de uitkering voor zichzelf. -/
  | vrij
  /-- "tot zekerheid" -/
  | zekerheid
  /-- "tot aflossing van een schuld". `beperktTotSchuld`: de aanwijzing is beperkt tot wat hem "ter zake … is verschuldigd". -/
  | aflossing (beperktTotSchuld : Bool)
  deriving DecidableEq, Repr

/-- Hoe iemand is aangewezen: "hetzij als hoofdgerechtigde, hetzij als beperkt gerechtigde" (art. 7:966 lid 1 onder a). -/
@[artikel "7:966" 1, artikel "7:966" 4]
inductive Begunstigingsrecht where
  | hoofdgerechtigde (doel : Begunstigingsdoel)
  /-- Bijvoorbeeld als vruchtgebruiker of pandhouder. -/
  | beperktGerechtigde (recht : Recht)
  deriving DecidableEq, Repr

/-- Art. 7:966 lid 4: als wat de aanwijzing geldt. Hoofdgerechtigde tot zekerheid is pandhouder; hoofdgerechtigde tot aflossing ook, tenzij de aanwijzing tot de schuld is beperkt. -/
@[artikel "7:966" 4]
def Begunstigingsrecht.geldtAls : Begunstigingsrecht → Begunstigingsrecht
  | .hoofdgerechtigde .zekerheid | .hoofdgerechtigde (.aflossing false) => .beperktGerechtigde .pand
  | r => r

/-- Is hij na toepassing van lid 4 hoofdgerechtigde? -/
@[artikel "7:966" 1, artikel "7:966" 4]
def Begunstigingsrecht.isHoofdgerechtigde (r : Begunstigingsrecht) : Bool := match r.geldtAls with
  | .hoofdgerechtigde _ => true
  | .beperktGerechtigde _ => false

/-- Art. 7:966 lid 4 met 3:253 lid 1: wat hij van de uitkering mag houden. Een pandhouder houdt af wat hem is verschuldigd; wie tot aflossing is aangewezen tot het bedrag van de schuld, krijgt niet meer dan dat. `none`: een ander beperkt recht, zoals vruchtgebruik, geeft geen deel van het bedrag zelf. -/
@[artikel "7:966" 4, artikel "3:253" 1]
def Begunstigingsrecht.houdt (r : Begunstigingsrecht) (uitkering verschuldigd : Nat) : Option Nat := match r.geldtAls with
  | .hoofdgerechtigde (.aflossing true) => some (min uitkering verschuldigd)
  | .hoofdgerechtigde _ => some uitkering
  | .beperktGerechtigde .pand => some (({ opbrengst := uitkering, pandhouders := [verschuldigd] } : Pandexecutie).verdeling.headD 0)
  | .beperktGerechtigde _ => none

/-- **Wie zijn bank als begunstigde aanwijst voor de hypotheek, geeft haar een pandrecht**: staat er nog € 60.000 open, dan houdt zij van € 100.000 niet meer dan € 60.000. Is de aanwijzing beperkt tot de schuld, dan is de bank zelf hoofdgerechtigde, met hetzelfde bedrag. Een vruchtgebruiker
blijft beperkt gerechtigde. -/
theorem art7_966_lid4_bank : let bank (d : Begunstigingsdoel) := Begunstigingsrecht.hoofdgerechtigde d; let vg := Begunstigingsrecht.beperktGerechtigde .vruchtgebruik
    (bank .zekerheid).geldtAls = .beperktGerechtigde .pand ∧ (bank (.aflossing false)).geldtAls = .beperktGerechtigde .pand ∧ (bank (.aflossing true)).geldtAls = bank (.aflossing true) ∧ (bank .vrij).geldtAls = bank .vrij ∧ vg.geldtAls = vg ∧
    [bank .vrij, bank .zekerheid, bank (.aflossing false), bank (.aflossing true), vg].map (·.isHoofdgerechtigde) = [true, false, false, true, false] ∧
    [bank .vrij, bank .zekerheid, bank (.aflossing false), bank (.aflossing true), vg].map (·.houdt 100000 60000) = [some 100000, some 60000, some 60000, some 60000, none] ∧
    [bank .zekerheid, bank (.aflossing true)].map (·.houdt 100000 150000) = [some 100000, some 100000] := by decide +kernel

/-! ## Bewind over het recht op uitkering (art. 7:966 lid 3) -/

/-- Een bewind over een recht op uitkering (art. 7:966 lid 1 onder b en lid 3). -/
@[artikel "7:966" 1, artikel "7:966" 3]
structure Uitkeringsbewind where
  /-- In wiens belang; de rechthebbende is hier de begunstigde. -/
  belang : Bewindbelang := { rechthebbende := true }
  /-- De dag waarop "de uitkering of de eerste van een reeks uitkeringen opeisbaar wordt". -/
  opeisbaarOp : Option Dag := none
  deriving DecidableEq, Repr

namespace Uitkeringsbewind

/-- Art. 7:966 lid 3 onder a met 4:178 lid 2: kan de opheffing worden verzocht? De vijf jaar van de begunstigde tellen vanaf de opeisbaarheid; de bewindvoerder hoeft niet te wachten. -/
@[artikel "7:966" 3, artikel "4:178" 2]
def opheffingMogelijk (b : Uitkeringsbewind) (r : Opheffingsreden) (doorBewindvoerder : Bool) (op : Dag) : Bool := match b.opeisbaarOp with
  | some d => r.verzoekMogelijk doorBewindvoerder b.belang d op
  | none => doorBewindvoerder && r.verzoekMogelijk true b.belang op op

/-- Art. 7:966 lid 3 onder a: de dag waarop het bewind door opzegging eindigt (4:178 lid 1, 4:179 lid 2, 4:180 lid 2 en 4:181), met termijnen vanaf de opeisbaarheid. -/
@[artikel "7:966" 3, artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 2]
def opgezegdPer (b : Uitkeringsbewind) (z : Bewindsopzegging) (soort : Opzegbaarbewind) : Option Dag := b.opeisbaarOp.bind (z.eindigtOp soort ·)

/-- Art. 7:966 lid 3 onder b: welk belang overblijft na een besluit tot opheffing. Besluiten verzekeringnemer én begunstigde en melden zij dat schriftelijk aan de bewindvoerder, dan blijft alleen wat in het belang van een ander is ingesteld. -/
@[artikel "7:966" 3]
def naBesluit (b : Uitkeringsbewind) (doorNemer doorBegunstigde : Bool) (melding : Option Verklaringsvorm) : Bewindbelang :=
  if doorNemer && doorBegunstigde && melding.any (·.voldoet true) then { b.belang with rechthebbende := false } else b.belang

end Uitkeringsbewind

/-- **Zet vader de uitkering voor zijn dochter onder bewind, dan kan zij vijf jaar na de uitkering de rechter vragen het zelf te mogen doen**, en niet vijf jaar na zijn overlijden. Is er nog niets opeisbaar, dan kan alleen de bewindvoerder het vragen. -/
theorem art7_966_lid3_a_termijn : let b : Uitkeringsbewind := { opeisbaarOp := some (Datum.nr ⟨2020, 3, 1⟩) }
    b.opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 1⟩) = false ∧ b.opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 2⟩) = true ∧ b.opheffingMogelijk .kanHetZelf true (Datum.nr ⟨2020, 3, 2⟩) = true ∧
    ({} : Uitkeringsbewind).opheffingMogelijk .kanHetZelf false (Datum.nr ⟨2025, 3, 2⟩) = false ∧ ({} : Uitkeringsbewind).opheffingMogelijk .kanHetZelf true (Datum.nr ⟨2025, 3, 2⟩) = true ∧
    { b with belang := { gemeenschappelijk := true } }.opgezegdPer { gedaan := Datum.nr ⟨2025, 3, 2⟩ } .gemeenschappelijkBelang = some (Datum.nr ⟨2025, 4, 2⟩) ∧ { b with belang := { gemeenschappelijk := true } }.opgezegdPer { gedaan := Datum.nr ⟨2025, 3, 1⟩ } .gemeenschappelijkBelang = none ∧
    ({} : Uitkeringsbewind).opgezegdPer { gedaan := Datum.nr ⟨2025, 3, 2⟩ } .gemeenschappelijkBelang = none := by decide +kernel

/-- **Vader en dochter kunnen het bewind samen opheffen, net als bij een schenking (7:182); bij een erfenis kan dat niet.** Eén van beiden is niet genoeg, een telefoontje aan de bewindvoerder ook niet, en het belang van een ander blijft. -/
theorem art7_966_lid3_b_samen (d : Dag) (w : Bewindbelang) : let b : Uitkeringsbewind := { belang := w }; let brief := some Verklaringsvorm.schriftelijk
    b.naBesluit true true brief = ({ uitgevoerd := d, belang := w } : Schenkingsbewind).naBesluit true ∧ b.naBesluit true false brief = w ∧ b.naBesluit false true brief = w ∧ b.naBesluit true true (some .mondeling) = w ∧ b.naBesluit true true none = w ∧
    (({} : Uitkeringsbewind).naBesluit true true brief).bestaat = false ∧ (({ belang := { rechthebbende := true, ander := true } } : Uitkeringsbewind).naBesluit true true brief) = { ander := true } ∧
    ((Bewindseinde.gemeenschappelijkBesluit true true).rest { rechthebbende := true }).bestaat = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Onherroepelijk, aanvaarden, weigeren en vervallen (art. 7:967 lid 1 en 7, 7:968 en 7:969) -/

/-- Wat er met de verzekering gebeurt (art. 7:967 en 7:968). -/
@[artikel "7:967" 1, artikel "7:967" 7, artikel "7:968"]
structure Polisverloop where
  /-- De dag waarop de verzekerde overleed: "degene op wiens leven of gezondheid de verzekering betrekking heeft" (art. 7:965). -/
  verzekerdeOverledenOp : Option Dag := none
  /-- Het risico eindigde door dat overlijden, en niet al eerder om een andere reden. -/
  risicoEindigtDoorOverlijden : Bool := true
  /-- De eerste dag waarop een uitkering opeisbaar werd. -/
  opeisbaarOp : Option Dag := none
  /-- Zij werd opeisbaar door de dood van de verzekerde. -/
  opeisbaarDoorDood : Bool := true
  deriving DecidableEq, Repr

/-- De aanwijzing van een derde als begunstigde, en wat er daarna mee gebeurt (art. 7:966–7:969). -/
@[artikel "7:966" 1, artikel "7:967" 1, artikel "7:968", artikel "7:969" 1, artikel "7:969" 2, artikel "7:969" 3]
structure Derdenaanwijzing where
  /-- Het nummer van de derde. -/
  wie : Nat
  recht : Begunstigingsrecht := .hoofdgerechtigde .vrij
  /-- De mededeling van de verzekeringnemer aan de verzekeraar (7:966 lid 1). -/
  mededeling : Polisverklaring
  /-- 7:966 lid 2: zij bemoeilijkt de nakoming onredelijk. -/
  onredelijkBemoeilijkt : Bool := false
  afwijzing : Option Verzekeraarsmededeling := none
  /-- 7:968 onder d: vanaf welke dag uit de overeenkomst volgt dat deze aanwijzing niet kan worden herroepen. -/
  vastVolgensPolis : Option Dag := none
  herroeping : Option Polisverklaring := none
  /-- 7:972: de toestemming van de begunstigde voor de herroeping. -/
  toestemmingBegunstigde : Option Verklaringsvorm := none
  /-- 7:969 lid 1: de verklaring van de derde dat hij aanvaardt. -/
  aanvaarding : Option Polisverklaring := none
  /-- 7:969 lid 1, derde zin: de toestemming van de verzekeringnemer. -/
  toestemmingNemer : Option Polisverklaring := none
  /-- 7:969 lid 2: de verklaring van de derde dat hij de aanwijzing afwijst. -/
  weigering : Option Polisverklaring := none
  /-- 7:969 lid 3: afstand van het recht op uitkering, en de dag. -/
  afstand : Option (Dag × Kwijtschelding) := none
  overledenOp : Option Dag := none
  /-- Stierven de verzekerde (de eerste) en deze derde (de tweede) op dezelfde dag, dan de volgorde. -/
  volgorde : Option Overlijdensvolgorde := none
  /-- 7:967 lid 1 en 7: er blijkt van een andere bedoeling. -/
  andereBedoeling : Bool := false
  deriving DecidableEq, Repr

namespace Derdenaanwijzing

/-- Art. 7:966 lid 1: de dag waarop de aanwijzing werkt. -/
@[artikel "7:966" 1]
def gedaanOp (a : Derdenaanwijzing) : Option Dag := a.mededeling.werktOp true

/-- Art. 7:966 lid 2: de dag waarop de verzekeraar deze aanwijzing heeft afgewezen. -/
@[artikel "7:966" 2]
def afgewezenOp (a : Derdenaanwijzing) : Option Dag := a.gedaanOp.bind fun g => Begunstigingsbeschikking.aanwijzen.afgewezenOp g a.onredelijkBemoeilijkt a.afwijzing

/-- Art. 7:968 onder b, c en d: vanaf welke dag de aanwijzing onherroepelijk is zonder dat de derde iets doet: de verzekerde overleed en daardoor eindigde het risico (b), een uitkering werd opeisbaar (c), of het volgt uit de overeenkomst (d). -/
@[artikel "7:968"]
def vastOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := eerste (eerste (if v.risicoEindigtDoorOverlijden then v.verzekerdeOverledenOp else none) v.opeisbaarOp) a.vastVolgensPolis

/-- Art. 7:969 lid 1: de dag waarop de derde verklaarde te aanvaarden op een manier die telt. Is de aanwijzing dan al onherroepelijk (7:968 onder b tot en met d), dan is elke verklaring aan de verzekeraar goed. Anders alleen een schriftelijke, samen met de schriftelijke toestemming van de
verzekeringnemer aan de verzekeraar (lezing 10). -/
@[artikel "7:969" 1]
def verklaardOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := a.gedaanOp.bind fun g => a.aanvaarding.bind fun p =>
  let vrij := (p.werktOp false).filter fun d => (a.vastOp v).any (· ≤ d)
  let metToestemming := (p.werktOp true).bind fun d => a.toestemmingNemer.bind fun t => (t.werktOp true).map (max d)
  (eerste vrij metToestemming).map (max g)

/-- Art. 7:966 lid 1 onder c met 7:968: de dag waarop de aanwijzing is herroepen; `none`: niet. Dat kan alleen zolang zij niet onherroepelijk is, tenzij de begunstigde er schriftelijk in toestemt (7:972, lezing 9). -/
@[artikel "7:966" 1, artikel "7:968", artikel "7:972" 1]
def herroepenOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := (a.herroeping.bind (·.werktOp true)).filter fun h =>
  a.gedaanOp.any (· ≤ h) && (a.toestemmingBegunstigde.any (·.voldoet true) || !(eerste (a.vastOp v) (a.verklaardOp v)).any (· ≤ h))

/-- De aanwijzing als derdenbeding (art. 6:253). Lid 3 en 4 van dat artikel gelden niet: de derde aanvaardt alleen door een verklaring aan de verzekeraar, en zwijgen is geen aanvaarding. -/
@[artikel "7:969" 1, artikel "6:253" 1, artikel "6:253" 2]
def alsBeding (a : Derdenaanwijzing) (v : Polisverloop) : Derdenbeding := { aanvaardOp := a.verklaardOp v, herroepenOp := a.herroepenOp v }

/-- Art. 7:969 lid 1, eerste zin: de dag waarop de derde zijn recht op uitkering door aanvaarding verkreeg. Was de aanwijzing toen al herroepen, dan kon dat niet meer (6:253 lid 2). -/
@[artikel "7:969" 1, artikel "6:253" 1, artikel "6:253" 2]
def aanvaardOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := (a.alsBeding v).vanaf

/-- Art. 7:968: de dag waarop de aanwijzing onherroepelijk werd: door aanvaarding (a) of op een van de andere gronden (b tot en met d). -/
@[artikel "7:968"]
def onherroepelijkOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := eerste (a.aanvaardOp v) (a.vastOp v)

/-- Art. 7:969 lid 2: de dag waarop de derde de aanwijzing afwees. Dat kan pas als zij onherroepelijk is volgens 7:968 onder b tot en met d, en niet meer na aanvaarding (lezing 11). Elke verklaring aan de verzekeraar is goed. -/
@[artikel "7:969" 2]
def geweigerdOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := (a.weigering.bind (·.werktOp false)).filter fun d => (a.vastOp v).any (· ≤ d) && !(a.aanvaardOp v).any (· ≤ d)

/-- Art. 7:969 lid 3 met 6:160: de dag waarop de derde zijn aanvaarding ongedaan maakte door afstand te doen van zijn recht. -/
@[artikel "7:969" 3, artikel "6:160" 1, artikel "6:160" 2]
def afstandOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := a.afstand.bind fun (d, k) => if k.gaatTeniet && (a.aanvaardOp v).any (· ≤ d) then some d else none

/-- Art. 7:967 lid 1: de dag waarop de aanwijzing door het overlijden van de begunstigde verviel. Alleen als hij toen nog niet had aanvaard (a) en ook nog geen uitkering opeisbaar was (b), "tenzij van een andere bedoeling blijkt" (lezing 4 en 5). -/
@[artikel "7:967" 1]
def vervallenOp (a : Derdenaanwijzing) (v : Polisverloop) : Option Dag := a.overledenOp.filter fun o =>
  !a.andereBedoeling && !(a.aanvaardOp v).any (· ≤ o) && !v.opeisbaarOp.any fun e => decide (e < o) || (e == o && a.volgorde != some .tweedeEerder)

/-- Art. 7:967 lid 7: valt de uitkering niet aan deze begunstigde ten deel omdat hij en de verzekerde gelijktijdig stierven of niemand weet wie het eerst? Alleen bij een uitkering door de dood van de verzekerde, en "tenzij van een andere bedoeling blijkt". Aanvaarding maakt geen verschil. -/
@[artikel "7:967" 7, artikel "4:2" 1]
def samenOverleden (a : Derdenaanwijzing) (v : Polisverloop) : Bool := v.opeisbaarDoorDood && a.volgorde == some .nietTeBepalen && !a.andereBedoeling

/-- Art. 7:966–7:969: hoe de derde op dag `op` tegenover de uitkering staat, in de woorden van art. 7:926 lid 2. Hij heeft het recht na aanvaarding, en kan het nog krijgen zolang de aanwijzing niet is afgewezen, herroepen, vervallen of opgegeven. -/
@[artikel "7:966" 2, artikel "7:967" 1, artikel "7:967" 7, artikel "7:968", artikel "7:969" 1, artikel "7:969" 2, artikel "7:969" 3, artikel "7:926" 2]
def positie (a : Derdenaanwijzing) (v : Polisverloop) (op : Dag) : Uitkeringspositie :=
  let al (d : Option Dag) : Bool := d.any (· ≤ op)
  if !al a.gedaanOp || al a.afgewezenOp || al (a.herroepenOp v) || al (a.vervallenOp v) || al (a.geweigerdOp v) || al (a.afstandOp v) || (al a.overledenOp && a.samenOverleden v) then .geen
  else if al (a.aanvaardOp v) then .recht else .kanAanvaarden

end Derdenaanwijzing

/-- Anna (1), op dag 10 per brief als begunstigde aangewezen: het uitgangspunt voor de voorbeelden. -/
def voorbeeldaanwijzing : Derdenaanwijzing := { wie := 1, mededeling := .brief 10 }

/-- **Zolang de verzekerde leeft, kan de begunstigde alleen op papier aanvaarden, en met een brief van de verzekeringnemer aan de verzekeraar erbij.** De dag van de laatste van beide telt. Na het overlijden is een telefoontje van de begunstigde genoeg, maar een telefoontje van
daarvoor wordt dan niet alsnog geldig. -/
theorem art7_969_lid1_aanvaarden : let a := voorbeeldaanwijzing; let leeft : Polisverloop := {}; let dood : Polisverloop := { verzekerdeOverledenOp := some 50 }; let b (d : Dag) := some (Polisverklaring.brief d); let t (d : Dag) := some (Polisverklaring.telefoon d)
    { a with aanvaarding := b 20, toestemmingNemer := b 25 }.aanvaardOp leeft = some 25 ∧ { a with aanvaarding := b 25, toestemmingNemer := b 20 }.aanvaardOp leeft = some 25 ∧ { a with aanvaarding := b 20 }.aanvaardOp leeft = none ∧ { a with toestemmingNemer := b 20 }.aanvaardOp leeft = none ∧
    { a with aanvaarding := t 20, toestemmingNemer := b 20 }.aanvaardOp leeft = none ∧ { a with aanvaarding := b 20, toestemmingNemer := t 20 }.aanvaardOp leeft = none ∧
    { a with aanvaarding := b 20, toestemmingNemer := some { Polisverklaring.brief 20 with aanVerzekeraar := false } }.aanvaardOp leeft = none ∧ { a with aanvaarding := t 50 }.aanvaardOp dood = some 50 ∧ { a with aanvaarding := t 49 }.aanvaardOp dood = none ∧
    { a with aanvaarding := some { Polisverklaring.telefoon 60 with aanVerzekeraar := false } }.aanvaardOp dood = none ∧ { a with aanvaarding := b 5, toestemmingNemer := b 5 }.aanvaardOp leeft = some 10 ∧
    { a with mededeling := .telefoon 10, aanvaarding := b 20, toestemmingNemer := b 20 }.aanvaardOp leeft = none := by decide

/-- **Bij een gewoon derdenbeding om niet is zwijgen aanvaarden en mag de derde zich tot elk van beide partijen richten (6:253 lid 3 en 4); bij een sommenverzekering niet.** Ook als de aanwijzing volgens de polis niet kan worden herroepen, moet de begunstigde zelf iets aan de verzekeraar
verklaren. -/
theorem art7_969_en_6_253 (d : Dag) (v : Polisverloop) (a : Derdenaanwijzing) (h : a.aanvaarding = none) : ({ onherroepelijkOmNiet := true, gehoord := some (d, false) } : Derdenbeding).vanaf = some d ∧ a.aanvaardOp v = none ∧ (a.alsBeding v).derdeHeeftRechtOver d d true = false := by
  have h1 : a.verklaardOp v = none := by simp [Derdenaanwijzing.verklaardOp, h]
  refine ⟨by simp [Derdenbeding.vanaf, eerste], ?_, ?_⟩ <;> simp [Derdenaanwijzing.aanvaardOp, Derdenaanwijzing.alsBeding, Derdenbeding.derdeHeeftRechtOver, Derdenbeding.vanaf, h1, eerste]

/-- **De vier gronden van 7:968.** Zonder een daarvan blijft de aanwijzing herroepelijk. Was de verzekering al afgelopen toen de verzekerde stierf, dan telt zijn overlijden niet; de eerste grond telt. -/
theorem art7_968_gronden : let a := voorbeeldaanwijzing; let b (d : Dag) := some (Polisverklaring.brief d)
    a.onherroepelijkOp {} = none ∧ { a with aanvaarding := b 20, toestemmingNemer := b 20 }.onherroepelijkOp {} = some 20 ∧ a.onherroepelijkOp { verzekerdeOverledenOp := some 50 } = some 50 ∧ a.onherroepelijkOp { verzekerdeOverledenOp := some 50, risicoEindigtDoorOverlijden := false } = none ∧
    a.onherroepelijkOp { opeisbaarOp := some 40 } = some 40 ∧ { a with vastVolgensPolis := some 30 }.onherroepelijkOp {} = some 30 ∧ { a with vastVolgensPolis := some 30 }.onherroepelijkOp { verzekerdeOverledenOp := some 50, opeisbaarOp := some 60 } = some 30 ∧
    a.onherroepelijkOp { verzekerdeOverledenOp := some 50, opeisbaarOp := some 60 } = some 50 := by decide

/-- **Tot de aanvaarding kan de verzekeringnemer zich bedenken, daarna alleen met een brief van de begunstigde.** Ook na het overlijden van de verzekerde, als een uitkering opeisbaar is of als de polis het uitsluit, kan hij niet meer terug. Herroepen gaat schriftelijk. -/
theorem art7_968_herroepen : let a := { voorbeeldaanwijzing with herroeping := some (Polisverklaring.brief 30) }; let b (d : Dag) := some (Polisverklaring.brief d)
    a.herroepenOp {} = some 30 ∧ a.positie {} 29 = .kanAanvaarden ∧ a.positie {} 30 = .geen ∧ { a with herroeping := some (.telefoon 30) }.herroepenOp {} = none ∧ { a with herroeping := b 9 }.herroepenOp {} = none ∧
    { a with aanvaarding := b 30, toestemmingNemer := b 30 }.herroepenOp {} = none ∧ { a with aanvaarding := b 31, toestemmingNemer := b 20 }.herroepenOp {} = some 30 ∧ { a with aanvaarding := b 31, toestemmingNemer := b 20 }.aanvaardOp {} = none ∧
    { a with aanvaarding := b 20, toestemmingNemer := b 20, toestemmingBegunstigde := some .schriftelijk }.positie {} 30 = .geen ∧ { a with aanvaarding := b 20, toestemmingNemer := b 20, toestemmingBegunstigde := some .mondeling }.positie {} 30 = .recht ∧
    a.herroepenOp { verzekerdeOverledenOp := some 30 } = none ∧ a.herroepenOp { verzekerdeOverledenOp := some 31 } = some 30 ∧ a.herroepenOp { opeisbaarOp := some 30 } = none ∧ { a with vastVolgensPolis := some 10 }.herroepenOp {} = none := by decide

/-- **Aangewezen is nog niet gerechtigd, maar telt voor afdeling 1 al wel mee (7:926 lid 2).** Na aanvaarding heeft Anna het recht. Wijst de verzekeraar de aanwijzing op tijd af, dan heeft zij niets. -/
theorem art7_966_969_positie : let a := voorbeeldaanwijzing; let b (d : Dag) := some (Polisverklaring.brief d)
    a.positie {} 9 = .geen ∧ a.positie {} 10 = .kanAanvaarden ∧ (a.positie {} 10).gerechtigde = true ∧ { a with aanvaarding := b 20, toestemmingNemer := b 20 }.positie {} 19 = .kanAanvaarden ∧ { a with aanvaarding := b 20, toestemmingNemer := b 20 }.positie {} 20 = .recht ∧
    { a with onredelijkBemoeilijkt := true, afwijzing := some (.brief 15) }.positie {} 15 = .geen ∧ { a with onredelijkBemoeilijkt := true, afwijzing := some (.brief 15) }.positie {} 14 = .kanAanvaarden ∧ { a with afwijzing := some (.brief 15) }.positie {} 15 = .kanAanvaarden := by decide +kernel

/-- **Wie de uitkering niet wil, kan haar na het overlijden met een telefoontje weigeren; wie al aanvaardde, moet het met de verzekeraar eens worden of hem een aanbod doen waarop die zwijgt.** Weigeren kan nog niet zolang de aanwijzing kan worden herroepen. -/
theorem art7_969_lid2_3_weigeren : let a := voorbeeldaanwijzing; let dood : Polisverloop := { verzekerdeOverledenOp := some 50, opeisbaarOp := some 50 }; let t (d : Dag) := some (Polisverklaring.telefoon d)
    { a with weigering := t 55 }.positie dood 55 = .geen ∧ { a with weigering := t 55 }.positie dood 54 = .kanAanvaarden ∧ { a with weigering := t 49 }.geweigerdOp dood = none ∧ { a with weigering := t 55 }.geweigerdOp {} = none ∧
    { a with aanvaarding := t 52, weigering := t 55 }.positie dood 55 = .recht ∧ { a with aanvaarding := t 56, weigering := t 55 }.geweigerdOp dood = some 55 ∧ { a with aanvaarding := t 52, afstand := some (55, .overeenkomst) }.positie dood 55 = .geen ∧
    { a with aanvaarding := t 52, afstand := some (55, .overeenkomst) }.positie dood 54 = .recht ∧ { a with aanvaarding := t 52, afstand := some (55, .aanbod true true false false) }.positie dood 55 = .geen ∧
    { a with aanvaarding := t 52, afstand := some (55, .aanbod true true true false) }.positie dood 55 = .recht ∧ { a with afstand := some (55, .overeenkomst) }.positie dood 55 = .kanAanvaarden := by decide

/-- **Sterft de begunstigde vóór de verzekerde, dan vervalt zijn aanwijzing, tenzij hij had aanvaard; dan erven zijn erfgenamen het recht.** Is er al een uitkering opeisbaar, dan vervalt zij ook niet. Overleeft hij de verzekerde, maar sterft hij voordat er iets opeisbaar is, dan vervalt
zij wel. -/
theorem art7_967_lid1_overlijden : let a := { voorbeeldaanwijzing with overledenOp := some 40 }; let b (d : Dag) := some (Polisverklaring.brief d)
    a.positie {} 40 = .geen ∧ a.positie {} 39 = .kanAanvaarden ∧ { a with aanvaarding := b 40, toestemmingNemer := b 20 }.positie {} 45 = .recht ∧ { a with aanvaarding := b 41, toestemmingNemer := b 20 }.positie {} 45 = .geen ∧
    a.positie { opeisbaarOp := some 39 } 45 = .kanAanvaarden ∧ a.positie { opeisbaarOp := some 41 } 45 = .geen ∧ a.positie { verzekerdeOverledenOp := some 39, opeisbaarOp := some 41 } 45 = .geen ∧ { a with andereBedoeling := true }.positie {} 45 = .kanAanvaarden := by decide

/-- **Verongelukken de verzekerde en de begunstigde samen, dan krijgt de begunstigde niets, ook niet als hij had aanvaard**, net zoals zij niet van elkaar erven (4:2). Stierf de begunstigde aantoonbaar als laatste, dan houdt zijn aanwijzing gevolg; stierf hij als eerste, dan alleen na
aanvaarding. Bij een uitkering die niet door de dood opeisbaar werd, geldt lid 7 niet. -/
theorem art7_967_lid7_samen : let v : Polisverloop := { verzekerdeOverledenOp := some 40, opeisbaarOp := some 40 }; let b := some (Polisverklaring.brief 20)
    let a (w : Overlijdensvolgorde) := { voorbeeldaanwijzing with overledenOp := some 40, volgorde := some w }; let ja (w : Overlijdensvolgorde) := { a w with aanvaarding := b, toestemmingNemer := b }
    [Overlijdensvolgorde.eersteEerder, .tweedeEerder, .nietTeBepalen].map (fun w => ((a w).positie v 45, (ja w).positie v 45)) = [(.kanAanvaarden, .recht), (.geen, .recht), (.geen, .geen)] ∧ (ja .nietTeBepalen).positie v 39 = .recht ∧
    { ja .nietTeBepalen with andereBedoeling := true }.positie v 45 = .recht ∧ (ja .nietTeBepalen).positie { v with opeisbaarDoorDood := false } 45 = .recht ∧ Overlijdensvolgorde.nietTeBepalen.eersteErftVanTweede = false := by decide

/-- **Alles op één dag.** Aanwijzen en herroepen kan op dezelfde dag, maar wat nooit geldig is aangewezen, valt niet te herroepen. Weigeren kan al op de dag van het overlijden, niet meer op de dag van de eigen aanvaarding, en afstand doen wel. -/
theorem art7_968_969_zelfdeDag : let a := voorbeeldaanwijzing; let dood : Polisverloop := { verzekerdeOverledenOp := some 50 }; let b (d : Dag) := some (Polisverklaring.brief d)
    { a with herroeping := b 10 }.herroepenOp {} = some 10 ∧ { a with mededeling := .telefoon 10, herroeping := b 30 }.herroepenOp {} = none ∧ { a with weigering := b 50 }.geweigerdOp dood = some 50 ∧
    { a with aanvaarding := b 55, weigering := b 55 }.geweigerdOp dood = none ∧ { a with aanvaarding := b 55, afstand := some (55, .overeenkomst) }.afstandOp dood = some 55 := by decide

/-! ## Wie is bedoeld (art. 7:967 lid 2 en 3) -/

/-- De tijd waarin iemand een hoedanigheid bezit, zoals die van echtgenoot van de verzekeringnemer (art. 7:967 lid 2). -/
@[artikel "7:967" 2]
structure Hoedanigheidsperiode where
  wie : Nat
  van : Dag
  /-- De laatste dag; `none`: hij bezit haar nog. -/
  tot : Option Dag := none
  deriving DecidableEq, Repr

/-- Bezit hij de hoedanigheid op dag `d`? -/
@[artikel "7:967" 2, artikel "7:967" 3]
def Hoedanigheidsperiode.op (h : Hoedanigheidsperiode) (d : Dag) : Bool := decide (h.van ≤ d) && h.tot.all (d ≤ ·)

/-- Een aanwijzing in hoedanigheid, zoals "mijn echtgenote", al dan niet met een naam erbij (art. 7:967 lid 2 en 3). -/
@[artikel "7:967" 2, artikel "7:967" 3]
structure Hoedanigheidsaanwijzing where
  naam : Option Nat := none
  houders : List Hoedanigheidsperiode
  /-- Wie door aanvaarding een onherroepelijke aanwijzing kreeg, en wanneer. -/
  aanvaard : Option (Nat × Dag) := none
  /-- Bewijs tegen het vermoeden van lid 2: voor wie de aanwijzing werkelijk was bedoeld. -/
  tegenbewijs : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Art. 7:967 lid 3: wie aanvaardde terwijl hij de hoedanigheid bezat. -/
@[artikel "7:967" 3]
def Hoedanigheidsaanwijzing.door (h : Hoedanigheidsaanwijzing) : Option Nat := h.aanvaard.bind fun (w, d) => if h.houders.any fun p => p.wie == w && p.op d then some w else none

/-- Art. 7:967 lid 2 en 3: ten behoeve van wie de aanwijzing is. Steeds voor wie in die hoedanigheid aanvaardde (lid 3); anders, behoudens tegenbewijs, voor wie bij naam is genoemd, en zonder naam voor wie de hoedanigheid bezit op dag `vast`, waarop de aanwijzing volgens 7:968 onder b tot en met d
onherroepelijk werd. `vast = none`: dat is nog niet gebeurd, en dan staat nog niemand vast. -/
@[artikel "7:967" 2, artikel "7:967" 3]
def Hoedanigheidsaanwijzing.begunstigden (h : Hoedanigheidsaanwijzing) (vast : Option Dag) : List Nat := match h.door with
  | some w => [w]
  | none => h.tegenbewijs.getD (match h.naam, vast with
    | some n, _ => [n]
    | none, some d => (h.houders.filter (·.op d)).map (·.wie)
    | none, none => [])

/-- **"Mijn echtgenote" is de vrouw met wie hij getrouwd is als hij sterft, niet die van toen hij de polis sloot.** Staat haar naam erbij, dan is het de genoemde vrouw, ook na de scheiding. Dat is een vermoeden: er is tegenbewijs mogelijk. Maar had de eerste vrouw tijdens het huwelijk
aanvaard, dan blijft zij het, wat er ook wordt bewezen; aanvaardde zij pas na de scheiding, dan niet. -/
theorem art7_967_lid2_3_echtgenote : let h : Hoedanigheidsaanwijzing := { houders := [{ wie := 1, van := 10, tot := some 30 }, { wie := 2, van := 40 }] }; let v : Polisverloop := { verzekerdeOverledenOp := some 50 }; let vast := voorbeeldaanwijzing.vastOp v
    h.begunstigden vast = [2] ∧ h.begunstigden (some 30) = [1] ∧ h.begunstigden (some 31) = [] ∧ h.begunstigden (some 40) = [2] ∧ h.begunstigden (some 9) = [] ∧ h.begunstigden none = [] ∧ { h with naam := some 1 }.begunstigden vast = [1] ∧
    { h with tegenbewijs := some [1] }.begunstigden vast = [1] ∧ { h with naam := some 1, tegenbewijs := some [2] }.begunstigden vast = [2] ∧ { h with aanvaard := some (1, 30), tegenbewijs := some [2] }.begunstigden vast = [1] ∧ { h with aanvaard := some (1, 31) }.begunstigden vast = [2] ∧
    { h with aanvaard := some (3, 20) }.begunstigden vast = [2] := by decide

/-! ## Erfgenamen, nalatenschap en kinderen (art. 7:967 lid 4, 5 en 6) -/

/-- Iemand die tot de nalatenschap van de verzekeringnemer of de verzekerde is geroepen (art. 7:967 lid 4 en 5). -/
@[artikel "7:967" 4, artikel "7:967" 5]
structure Geroepene where
  wie : Nat := 0
  /-- De verhouding waarin hij als erfgenaam is geroepen, als gewicht. -/
  geroepenVoor : Nat
  /-- Zijn keuze (4:190); `none`: nog niet gekozen. -/
  keuze : Option Erfkeuze := none
  /-- De verhouding waarin hij in de nalatenschap deelt, als gewicht. Verwerpt een ander, dan kan dat meer zijn dan waarvoor hij was geroepen. -/
  deelt : Nat := geroepenVoor
  deriving DecidableEq, Repr

/-- Heeft hij de nalatenschap aanvaard, zuiver of beneficiair? -/
@[artikel "7:967" 5, artikel "4:190" 1]
def Geroepene.heeftAanvaard (g : Geroepene) : Bool := g.keuze == some .zuiver || g.keuze == some .beneficiair

/-- Art. 7:967 lid 4: wie zonder testament als erfgenaam is geroepen (4:10) "ongeacht of zij haar hebben aanvaard": wie verwierp, telt mee alsof hij dat niet had gedaan. Wie onwaardig of onterfd is, is niet geroepen. -/
@[artikel "7:967" 4, artikel "4:10"]
def art7_967_lid4_geroepen (ks : List Erfkandidaat) : List Erfkandidaat := art4_10_erfgenamen (ks.map fun k => if k.weg == some .verworpen then { k with weg := none } else k)

/-- Art. 7:967 lid 4: zijn "de erfgenamen" aangewezen, dan krijgt ieder die is geroepen zijn deel "in dezelfde verhouding als waarin zij tot de nalatenschap zijn geroepen". -/
@[artikel "7:967" 4]
def art7_967_lid4_verdeling (uitkering : Nat) (gs : List Geroepene) : List Nat := evenredig uitkering (gs.map (·.geroepenVoor))

/-- Art. 7:967 lid 5: is "de nalatenschap" aangewezen, dan krijgen alleen de erfgenamen die haar hebben aanvaard een deel, "in dezelfde verhouding als waarin zij in de nalatenschap delen". Wie niet aanvaardde, staat op nul. -/
@[artikel "7:967" 5]
def art7_967_lid5_verdeling (uitkering : Nat) (gs : List Geroepene) : List Nat := evenredig uitkering (gs.map fun g => if g.heeftAanvaard then g.deelt else 0)

/-- **Wie vaders erfenis vol schulden verwerpt, krijgt toch zijn deel van de polis als die op "mijn erfgenamen" staat, en niets als zij op "mijn nalatenschap" staat.** In het tweede geval gaat zijn deel naar wie wel aanvaardde, ook als dat beneficiair was. Wie nog niet koos, telt bij de nalatenschap niet
mee. -/
theorem art7_967_lid4_5_verwerpen (u : Nat) (gs : List Geroepene) : let g (k : Option Erfkeuze) (deelt : Nat) : Geroepene := { geroepenVoor := 1, keuze := k, deelt := deelt }
    let drie := [g (some .zuiver) 2, g (some .beneficiair) 1, g (some .verworpen) 0]
    art7_967_lid4_verdeling 900 drie = [300, 300, 300] ∧ art7_967_lid5_verdeling 900 drie = [600, 300, 0] ∧ art7_967_lid5_verdeling 900 [g (some .zuiver) 1, g none 1] = [900, 0] ∧ (art7_967_lid4_verdeling u gs).sum ≤ u ∧ (art7_967_lid5_verdeling u gs).sum ≤ u :=
  ⟨by decide, by decide, by decide, evenredig_nietMeer _ _, evenredig_nietMeer _ _⟩

/-- **Zijn "de erfgenamen" aangewezen, dan krijgt ieder van de polis hetzelfde deel als 4:11 hem van de nalatenschap toedeelt.** Verwerpt het enige kind, dan erven de ouders (4:10), maar krijgt het kind nog steeds de uitkering; een onwaardig of onterfd kind niet. -/
theorem art7_967_lid4_en_4_11 (u : Nat) (es : List Erfhoofd) : art7_967_lid4_verdeling u ((art4_11_gewichten es).map fun g => { geroepenVoor := g }) = art4_11_erfdelen u es ∧
    (let gezin (w : Option Wegvalgrond) : List Erfkandidaat := [{ band := .kind, weg := w }, { band := .ouder }]; let wie (ks : List Erfkandidaat) := ks.map (·.band)
     wie (art4_10_erfgenamen (gezin (some .verworpen))) = [.ouder] ∧ wie (art7_967_lid4_geroepen (gezin (some .verworpen))) = [.kind] ∧ wie (art7_967_lid4_geroepen (gezin none)) = [.kind] ∧
     [Wegvalgrond.bestaatNietMeer, .onwaardig, .onterfd, .erfrechtVervallen].map (fun w => wie (art7_967_lid4_geroepen (gezin (some w)))) = [[.ouder], [.ouder], [.ouder], [.ouder]]) := by
  refine ⟨?_, by decide⟩
  simp [art7_967_lid4_verdeling, art4_11_erfdelen, List.map_map, Function.comp_def]

/-- **Bij de wettelijke verdeling krijgt moeder alle goederen van de nalatenschap, maar niet de polis die op de erfgenamen of op de nalatenschap staat**: daarvan krijgen de kinderen meteen hun deel (4:13 tegenover 7:967 lid 4 en 5). -/
theorem art7_967_en_4_13 : let gezin : List Geroepene := [{ wie := 1, geroepenVoor := 1, keuze := some .zuiver }, { wie := 2, geroepenVoor := 1, keuze := some .zuiver }, { wie := 3, geroepenVoor := 1, keuze := some .zuiver }]
    (Nagelatenpositie.recht true).opvolger true = .echtgenoot ∧ art7_967_lid4_verdeling 9000 gezin = [3000, 3000, 3000] ∧ art7_967_lid5_verdeling 9000 gezin = [3000, 3000, 3000] := by decide

/-- Art. 7:967 lid 6: de verdeling als "kinderen" zijn aangewezen: de afstammelingen van een kind dat wegvalt, komen bij plaatsvervulling in zijn plaats (4:12), per staak (lezing 7). -/
@[artikel "7:967" 6, artikel "4:12" 1, artikel "4:12" 2]
def art7_967_lid6_verdeling (uitkering : Nat) (kinderen : List Stamtak) : List (String × Nat) := art4_12_staaksgewijs Erfband.kind.graad uitkering kinderen

/-- **Staat de polis op "mijn kinderen" en is een zoon al overleden, dan krijgen zijn kinderen samen zijn deel.** De gewone regel dat een aanwijzing door overlijden vervalt (lid 1), zou zijn deel aan de anderen laten. Een dochter die leeft, sluit haar eigen kinderen uit. -/
theorem art7_967_lid6_kleinkinderen : art7_967_lid6_verdeling 600 [.tak "Anna" none [.tak "Gijs" none []], .tak "Bram" (some .bestaatNietMeer) [.tak "Cas" none [], .tak "Daan" none []]] = [("Anna", 300), ("Cas", 150), ("Daan", 150)] ∧
    art7_967_lid6_verdeling 600 [.tak "Anna" none [], .tak "Bram" (some .bestaatNietMeer) []] = [("Anna", 600)] ∧ { voorbeeldaanwijzing with overledenOp := some 40 }.positie {} 40 = .geen := by decide +kernel

/-! ## Opzet (art. 7:973) -/

/-- Wat de veroordeelde met het risico te maken had (art. 7:973). -/
@[artikel "7:973"]
inductive Risicobetrokkenheid where
  /-- Hij heeft "de verwezenlijking van het risico … teweeg … gebracht". -/
  | teweeggebracht
  /-- Hij heeft "daaraan … meegewerkt". -/
  | meegewerkt
  /-- Het bleef bij een poging: het risico heeft zich niet daardoor verwezenlijkt. -/
  | poging
  deriving DecidableEq, Repr

/-- Een veroordeling (art. 7:973). -/
@[artikel "7:973"]
structure Risicoveroordeling where
  wie : Nat
  onherroepelijk : Bool := true
  opzettelijk : Bool := true
  rol : Risicobetrokkenheid := .teweeggebracht
  deriving DecidableEq, Repr

/-- Art. 7:973: kan de veroordeelde aan de overeenkomst geen rechten ontlenen? -/
@[artikel "7:973"]
def Risicoveroordeling.sluitUit (r : Risicoveroordeling) : Bool := r.onherroepelijk && r.opzettelijk && (r.rol == .teweeggebracht || r.rol == .meegewerkt)

/-- **Wie de verzekerde opzettelijk doodde, of daaraan meewerkte, krijgt de uitkering niet, maar pas na een onherroepelijke veroordeling.** Voor de erfenis geldt ook 4:3, met twee verschillen: daar is een poging genoeg, en daar helpt vergeving. -/
theorem art7_973_en_4_3 (w : Nat) : let r : Risicoveroordeling := { wie := w }
    r.sluitUit = true ∧ { r with rol := .meegewerkt }.sluitUit = true ∧ { r with rol := .poging }.sluitUit = false ∧ { r with onherroepelijk := false }.sluitUit = false ∧ { r with opzettelijk := false }.sluitUit = false ∧
    art4_3_onwaardig [(.ombrengen true, false)] = true ∧ art4_3_onwaardig [(.ombrengen true .poging, false)] = true ∧ art4_3_onwaardig [(.ombrengen true, true)] = false ∧ art4_3_onwaardig [(.ombrengen false, false)] = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Aan wie de uitkering toekomt (art. 7:965 en 7:967 lid 8) -/

/-- Een sommenverzekering met haar begunstigden (art. 7:965–7:973). -/
@[artikel "7:965", artikel "7:966" 1, artikel "7:967" 8, artikel "7:973"]
structure Sommenpolis where
  nemer : Nat := 0
  /-- Art. 7:965: "degene op wiens leven of gezondheid de verzekering betrekking heeft". -/
  verzekerde : Nat := 0
  /-- 7:966 lid 1 onder a: de verzekeringnemer wees naast de derden ook zichzelf aan. -/
  ookZichzelf : Bool := false
  derden : List Derdenaanwijzing := []
  verloop : Polisverloop := {}
  veroordelingen : List Risicoveroordeling := []
  deriving DecidableEq, Repr

namespace Sommenpolis

/-- Art. 7:973: kan deze persoon aan de polis geen rechten ontlenen? -/
@[artikel "7:973"]
def uitgesloten (p : Sommenpolis) (wie : Nat) : Bool := p.veroordelingen.any fun r => r.wie == wie && r.sluitUit

/-- De aanwijzingen van derden die op dag `op` gevolg hebben: de derde heeft het recht of kan het nog aanvaarden, en is niet uitgesloten (lezing 13). -/
@[artikel "7:967" 8, artikel "7:973"]
def metGevolg (p : Sommenpolis) (op : Dag) : List Derdenaanwijzing := p.derden.filter fun a => (a.positie p.verloop op).gerechtigde && !p.uitgesloten a.wie

/-- Art. 7:966 lid 1 en 7:967 lid 8: wie op dag `op` als hoofdgerechtigde het recht op uitkering heeft of kan aanvaarden. Zonder derde, of als geen enkele aanwijzing van een derde gevolg heeft, is dat de verzekeringnemer; is hij of een derde met het recht overleden, dan treden diens erfgenamen in zijn plaats. -/
@[artikel "7:965", artikel "7:966" 1, artikel "7:967" 8, artikel "7:973"]
def gerechtigden (p : Sommenpolis) (op : Dag) : List Nat :=
  let derden := ((p.metGevolg op).filter (·.recht.isHoofdgerechtigde)).map (·.wie)
  (if (p.ookZichzelf || derden.isEmpty) && !p.uitgesloten p.nemer then [p.nemer] else []) ++ derden

/-- Wie op dag `op` als beperkt gerechtigde is aangewezen, ook volgens 7:966 lid 4, en met welk recht. -/
@[artikel "7:966" 1, artikel "7:966" 4]
def beperktGerechtigden (p : Sommenpolis) (op : Dag) : List (Nat × Begunstigingsrecht) := ((p.metGevolg op).filter (!·.recht.isHoofdgerechtigde)).map fun a => (a.wie, a.recht.geldtAls)

end Sommenpolis

/-- **Wijst niemand iemand aan, of valt elke aangewezene weg, dan is de uitkering voor de verzekeringnemer (0).** Valt één van twee weg, dan houdt de ander het recht. Wees hij ook zichzelf aan, dan staat hij naast hen. De bank met een pandrecht laat het hoofdrecht bij hem. -/
theorem art7_967_lid8_terugval : let a := voorbeeldaanwijzing; let dood := { a with overledenOp := some 20 }; let c : Derdenaanwijzing := { a with wie := 2 }; let bank : Derdenaanwijzing := { a with wie := 9, recht := .hoofdgerechtigde .zekerheid }; let g (p : Sommenpolis) := p.gerechtigden 30
    g {} = [0] ∧ g { derden := [a] } = [1] ∧ ({ derden := [a] } : Sommenpolis).gerechtigden 9 = [0] ∧ g { derden := [dood] } = [0] ∧ g { derden := [dood, c] } = [2] ∧ g { derden := [a, c] } = [1, 2] ∧ g { derden := [a], ookZichzelf := true } = [0, 1] ∧
    g { derden := [bank] } = [0] ∧ ({ derden := [bank, a] } : Sommenpolis).beperktGerechtigden 30 = [(9, .beperktGerechtigde .pand)] ∧ g { derden := [bank, a] } = [1] := by decide

/-- **Vermoordt Anna haar man voor de verzekering, dan gaat de uitkering naar de andere begunstigde, en is die er niet naar de nalatenschap van haar man.** Zolang zij niet onherroepelijk is veroordeeld, houdt zij haar recht. Was zij zelf verzekeringnemer, dan krijgt zij ook langs die weg niets. -/
theorem art7_973_wieDan : let v : Polisverloop := { verzekerdeOverledenOp := some 50, opeisbaarOp := some 50 }; let p : Sommenpolis := { derden := [voorbeeldaanwijzing], verloop := v, veroordelingen := [{ wie := 1 }] }
    p.gerechtigden 60 = [0] ∧ { p with derden := [voorbeeldaanwijzing, { voorbeeldaanwijzing with wie := 2 }] }.gerechtigden 60 = [2] ∧ { p with veroordelingen := [{ wie := 1, onherroepelijk := false }] }.gerechtigden 60 = [1] ∧
    { p with veroordelingen := [{ wie := 3 }] }.gerechtigden 60 = [1] ∧ { p with nemer := 1, derden := [] }.gerechtigden 60 = [] := by decide

/-! ## Overdragen (art. 7:970) -/

/-- Wat uit een sommenverzekering wordt overgedragen (art. 7:970 lid 1). -/
@[artikel "7:970" 1]
inductive Polisoverdracht where
  /-- Alle rechten van de verzekeringnemer samen. -/
  | gezamenlijk
  /-- Eén recht. `vorderingsrecht`: het is een vorderingsrecht, en niet bijvoorbeeld de bevoegdheid om een begunstigde aan te wijzen; `uitgesloten`: uit de wet of de overeenkomst volgt dat het niet afzonderlijk kan worden overgedragen. -/
  | afzonderlijk (vorderingsrecht uitgesloten : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:970 lid 1: laat dit lid deze overdracht toe? De rechten van de verzekeringnemer "slechts gezamenlijk"; een vorderingsrecht ook apart, voor zover wet of overeenkomst niet anders meebrengt. -/
@[artikel "7:970" 1]
def Polisoverdracht.mag : Polisoverdracht → Bool
  | .gezamenlijk => true
  | .afzonderlijk vorderingsrecht uitgesloten => vorderingsrecht && !uitgesloten

/-- De levering van rechten uit de verzekering (art. 7:970 lid 2). -/
@[artikel "7:970" 2]
structure Polislevering where
  akteOp : Dag
  /-- De akte is daartoe bestemd. -/
  bestemd : Bool := true
  /-- De mededeling aan de verzekeraar. -/
  mededeling : Option Cessiemededeling := none
  deriving DecidableEq, Repr

/-- Art. 7:970 lid 2: de dag waarop de rechten zijn geleverd: als de akte er is én de verzekeraar schriftelijk is ingelicht "door de vervreemder of de verkrijger". Verder als een gewone cessie (3:94 lid 1). -/
@[artikel "7:970" 2, artikel "3:94" 1]
def Polislevering.geleverdOp (l : Polislevering) : Option Dag := if l.bestemd then ({ akteOp := l.akteOp, mededelingen := [l.mededeling.filter (·.schriftelijk)] } : Cessie).overgegaanOp else none

/-- Art. 7:970: de dag waarop de overdracht rond is, voor zover dit artikel daarover gaat. -/
@[artikel "7:970" 1, artikel "7:970" 2]
def Polisoverdracht.overOp (o : Polisoverdracht) (l : Polislevering) : Option Dag := if o.mag then l.geleverdOp else none

/-- **De polis gaat in haar geheel over of niet; alleen een vordering, zoals die op een vervallen uitkering, kan er los uit.** Het recht om de begunstigde te kiezen kan niemand apart verkopen. -/
theorem art7_970_lid1_gezamenlijk (u : Bool) : Polisoverdracht.gezamenlijk.mag = true ∧ (Polisoverdracht.afzonderlijk true false).mag = true ∧ (Polisoverdracht.afzonderlijk true true).mag = false ∧ (Polisoverdracht.afzonderlijk false u).mag = false ∧
    (Polisoverdracht.afzonderlijk false u).overOp { akteOp := 5, mededeling := some { op := 8 } } = none ∧ Polisoverdracht.gezamenlijk.overOp { akteOp := 5, mededeling := some { op := 8 } } = some 8 := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- **Een gewone vordering kan men leveren met een telefoontje aan de schuldenaar, of zonder mededeling bij de notaris (3:94); rechten uit een polis niet.** De verzekeraar moet een brief krijgen, van de oude of de nieuwe rechthebbende. -/
theorem art7_970_lid2_en_3_94 : let m : Cessiemededeling := { op := 8 }; let l : Polislevering := { akteOp := 5, mededeling := some m }
    l.geleverdOp = some 8 ∧ { l with mededeling := some { m with schriftelijk := false } }.geleverdOp = none ∧ Cessie.overgegaanOp { akteOp := 5, mededelingen := [some { m with schriftelijk := false }] } = some 8 ∧ { l with mededeling := none }.geleverdOp = none ∧
    Cessie.overgegaanOp { akteOp := 5, vorm := .stilAuthentiek } = some 5 ∧ { l with mededeling := some { m with door := .verkrijger } }.geleverdOp = some 8 ∧ { l with bestemd := false }.geleverdOp = none ∧ { l with akteOp := 9 }.geleverdOp = some 9 := by decide

/-! ## Verpanden (art. 7:971) -/

/-- Art. 7:971 lid 1 met 3:236 lid 2 en 7:970 lid 2: de dag waarop een pandrecht op rechten uit de polis is gevestigd. Art. 3:239 "mist … toepassing", dus een stil pandrecht kan niet; het pandrecht wordt gevestigd zoals de rechten worden geleverd. -/
@[artikel "7:971" 1, artikel "7:970" 2, artikel "3:236" 2, artikel "3:239" 1]
def art7_971_lid1_gevestigdOp (p : Pandvestiging) (l : Polislevering) : Option Dag := if p != .stil && p.geldig (.vordering .opNaam) then l.geleverdOp else none

/-- **Een bank kan een gewone vordering stil in pand nemen, een levensverzekering niet**: de verzekeraar moet het weten. -/
theorem art7_971_lid1_geenStilPand (l : Polislevering) : let open_ := Pandvestiging.zoalsLevering .akteEnMededeling
    Pandvestiging.stil.geldig (.vordering .opNaam) = true ∧ art7_971_lid1_gevestigdOp .stil l = none ∧ art7_971_lid1_gevestigdOp open_ { akteOp := 5, mededeling := some { op := 8 } } = some 8 ∧ art7_971_lid1_gevestigdOp open_ { akteOp := 5 } = none ∧
    art7_971_lid1_gevestigdOp (.inMacht false) { akteOp := 5, mededeling := some { op := 8 } } = none := ⟨by decide, by simp [art7_971_lid1_gevestigdOp], by decide, by decide, by decide⟩

/-- Een bepaling waarin de pandgever een rol heeft (art. 7:971 lid 2). -/
@[artikel "7:971" 2]
inductive Pandgeverbepaling where
  /-- Innen van de verpande vordering (3:246). -/
  | art3_246
  /-- De opbrengst en het overschot (3:253). -/
  | art3_253
  /-- De verdeling bij meer gerechtigden (490b Rv). -/
  | rv490b
  | andere
  deriving DecidableEq, Repr

/-- Wie de plaats van de pandgever inneemt. -/
@[artikel "7:971" 2]
inductive Pandgeverrol where
  | pandgever
  | hoofdgerechtigde
  deriving DecidableEq, Repr

/-- Art. 7:971 lid 2, eerste zin: wie bij deze bepaling geldt als pandgever. Alleen bij een pandrecht op een recht op uitkering, en alleen voor 3:246, 3:253 en 490b Rv. -/
@[artikel "7:971" 2, artikel "3:246" 1, artikel "3:253" 1]
def Pandgeverbepaling.pandgeverIs (b : Pandgeverbepaling) (opRechtOpUitkering : Bool) : Pandgeverrol := if opRechtOpUitkering && b != .andere then .hoofdgerechtigde else .pandgever

/-- Art. 7:971 lid 2, eerste zin, met 3:246: mag deze partij de uitkering innen? De hoofdgerechtigde staat daar waar 3:246 de pandgever noemt; een ander dan hij of de pandhouder int niet. -/
@[artikel "7:971" 2, artikel "3:246" 1, artikel "3:246" 4]
def art7_971_lid2_magInnen (partij : Pandgeverrol) (opRechtOpUitkering toestemming : Bool) (mededelingen : List Pandmededeling) : Bool :=
  partij == Pandgeverbepaling.art3_246.pandgeverIs opRechtOpUitkering && (Inner.pandgever toestemming).magInnen mededelingen

/-- Art. 7:971 lid 2, tweede zin: moet de pandhouder de derde in de gelegenheid stellen om te aanvaarden? Als het pandrecht op een recht op uitkering rust en die derde als hoofdgerechtigde is aangewezen, maar nog niet heeft aanvaard. -/
@[artikel "7:971" 2]
def art7_971_lid2_gelegenheid (a : Derdenaanwijzing) (v : Polisverloop) (opRechtOpUitkering : Bool) (op : Dag) : Bool := opRechtOpUitkering && a.recht.isHoofdgerechtigde && a.positie v op == .kanAanvaarden

/-- **Is de uitkering aan de bank verpand en de dochter begunstigde, dan treedt zij bij het innen en voor het overschot in de plaats van haar vader.** Voor de andere regels over pand blijft hij de pandgever, en bij een pandrecht op de andere rechten uit de polis ook. Heeft zij nog niet aanvaard, dan moet de bank
haar daartoe de kans geven. -/
theorem art7_971_lid2_hoofdgerechtigde : let bs := [Pandgeverbepaling.art3_246, .art3_253, .rv490b, .andere]; let mee : List Pandmededeling := [{ stil := false }]; let b := some (Polisverklaring.brief 20); let a := voorbeeldaanwijzing
    bs.map (·.pandgeverIs true) = [.hoofdgerechtigde, .hoofdgerechtigde, .hoofdgerechtigde, .pandgever] ∧ bs.map (·.pandgeverIs false) = [.pandgever, .pandgever, .pandgever, .pandgever] ∧
    art7_971_lid2_magInnen .hoofdgerechtigde true true mee = true ∧ art7_971_lid2_magInnen .hoofdgerechtigde true false mee = false ∧ art7_971_lid2_magInnen .pandgever true true mee = false ∧ art7_971_lid2_magInnen .pandgever false true mee = true ∧
    art7_971_lid2_gelegenheid a {} true 20 = true ∧ art7_971_lid2_gelegenheid a {} false 20 = false ∧ art7_971_lid2_gelegenheid { a with aanvaarding := b, toestemmingNemer := b } {} true 20 = false ∧ art7_971_lid2_gelegenheid { a with recht := .beperktGerechtigde .vruchtgebruik } {} true 20 = false ∧ art7_971_lid2_gelegenheid a {} true 9 = false := by decide

/-- Aan wie na de executie moet worden betaald, en door wie (art. 7:971 lid 2 en 3). -/
@[artikel "7:971" 2, artikel "7:971" 3]
inductive Overschotbetaling where
  /-- De pandhouder betaalt de hoofdgerechtigde, of bij een ander pandrecht de pandgever. -/
  | doorPandhouder (aan : Pandgeverrol) (bedrag : Nat)
  /-- De pandhouder droeg het af aan de verzekeraar, die het aan de hoofdgerechtigde verschuldigd is. -/
  | doorVerzekeraar (aanHoofdgerechtigde : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:971 lid 2 en 3 met 3:253 lid 1, tweede zin: wat er met het overschot gebeurt. Bij een pandrecht op een recht op uitkering kan de pandhouder het ook aan de verzekeraar afdragen. `none`: er zijn andere gerechtigden of beslagleggers, en dan geldt 490b Rv. -/
@[artikel "7:971" 2, artikel "7:971" 3, artikel "3:253" 1]
def art7_971_lid3_overschot (e : Pandexecutie) (opRechtOpUitkering aanVerzekeraar : Bool) : Option Overschotbetaling := e.voorPandgever.map fun b =>
  if opRechtOpUitkering && aanVerzekeraar then .doorVerzekeraar b else .doorPandhouder (Pandgeverbepaling.art3_253.pandgeverIs opRechtOpUitkering) b

vereist WetboekVanBurgerlijkeRechtsvordering art "490b" voor art7_971_lid3_overschot omdat "art. 7:971 lid 2: de hoofdgerechtigde komt ook bij de verdeling volgens art. 490b Rv in de plaats van de pandgever"

/-- **Wat de bank van de uitkering overhoudt, is voor de begunstigde, rechtstreeks of via de verzekeraar.** Van € 100.000 met een schuld van € 60.000 is dat € 40.000. De omweg via de verzekeraar kan alleen bij een pandrecht op het recht op uitkering, en bij beslag verdeelt de bank het niet zelf. -/
theorem art7_971_lid3_overschot_bank (v : Bool) : let e : Pandexecutie := { opbrengst := 100000, pandhouders := [60000] }
    art7_971_lid3_overschot e true false = some (.doorPandhouder .hoofdgerechtigde 40000) ∧ art7_971_lid3_overschot e true true = some (.doorVerzekeraar 40000) ∧ art7_971_lid3_overschot e false v = some (.doorPandhouder .pandgever 40000) ∧
    art7_971_lid3_overschot { e with anderRechtOfBeslag := true } true v = none := by cases v <;> decide

/-! ## Toestemming (art. 7:972) -/

/-- In welke rol iemands toestemming nodig kan zijn (art. 7:972 lid 1). -/
@[artikel "7:972" 1]
inductive Polisbetrokkene where
  /-- a: een begunstigde. `onherroepelijk`: zijn aanwijzing is onherroepelijk volgens 7:968. -/
  | begunstigde (onherroepelijk : Bool)
  /-- b: wie een beperkt recht heeft op de rechten van de verzekeringnemer of op het recht op een uitkering. -/
  | beperktGerechtigde
  deriving DecidableEq, Repr

/-- Wat een handeling van de verzekeringnemer voor een betrokkene betekent, en of die toestemt (art. 7:972). -/
@[artikel "7:972" 1, artikel "7:972" 2]
structure Polistoestemming where
  rol : Polisbetrokkene
  /-- Lid 2: de handeling zou zijn rechtspositie wijzigen. -/
  wijzigtPositie : Bool := true
  /-- De toestemming die hij gaf, en hoe; `none`: geen. -/
  gegeven : Option Verklaringsvorm := none
  deriving DecidableEq, Repr

/-- Art. 7:972 lid 1 en 2: is de toestemming van deze betrokkene nodig? -/
@[artikel "7:972" 1, artikel "7:972" 2]
def Polistoestemming.nodig (t : Polistoestemming) : Bool := t.wijzigtPositie && match t.rol with
  | .begunstigde onherroepelijk => onherroepelijk
  | .beperktGerechtigde => true

/-- Art. 7:972: kan de verzekeringnemer dit recht uit de overeenkomst uitoefenen? Ieder wiens toestemming nodig is, moet die schriftelijk hebben gegeven (3:37 lid 2). -/
@[artikel "7:972" 1, artikel "7:972" 2, artikel "3:37" 2]
def art7_972_mag (betrokkenen : List Polistoestemming) : Bool := betrokkenen.all fun t => !t.nodig || t.gegeven.any (·.voldoet true)

/-- De begunstigde als betrokkene op dag `op`: is zijn aanwijzing dan onherroepelijk? -/
@[artikel "7:972" 1, artikel "7:968"]
def Derdenaanwijzing.alsBetrokkene (a : Derdenaanwijzing) (v : Polisverloop) (op : Dag) : Polisbetrokkene := .begunstigde ((a.positie v op).gerechtigde && (a.onherroepelijkOp v).any (· ≤ op))

/-- **Heeft Anna aanvaard, dan kan haar man de polis niet meer zonder haar handtekening afkopen of de bank erin laten; daarvoor wel.** Een ander rekeningnummer voor de premie mag hij zelf doorgeven. Is de polis ook verpand, dan moeten Anna én de bank tekenen. -/
theorem art7_972_toestemming : let b := some (Polisverklaring.brief 20); let a := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let ja := some Verklaringsvorm.schriftelijk
    let anna (op : Dag) (g : Option Verklaringsvorm) : Polistoestemming := { rol := a.alsBetrokkene {} op, gegeven := g }; let bank (g : Option Verklaringsvorm) : Polistoestemming := { rol := .beperktGerechtigde, gegeven := g }
    art7_972_mag [anna 19 none] = true ∧ art7_972_mag [anna 20 none] = false ∧ art7_972_mag [anna 20 ja] = true ∧ art7_972_mag [anna 20 (some .mondeling)] = false ∧ art7_972_mag [{ anna 20 none with wijzigtPositie := false }] = true ∧
    art7_972_mag [bank none] = false ∧ art7_972_mag [{ bank none with wijzigtPositie := false }] = true ∧ art7_972_mag [anna 20 ja, bank none] = false ∧ art7_972_mag [anna 20 none, bank ja] = false ∧ art7_972_mag [anna 20 ja, bank ja] = true ∧ art7_972_mag [] = true ∧
    { a with afstand := some (25, .overeenkomst) }.alsBetrokkene {} 25 = .begunstigde false ∧ voorbeeldaanwijzing.alsBetrokkene {} 20 = .begunstigde false := by decide

/-! ## Afwijken bij overeenkomst (art. 7:974) -/

/-- Art. 7:974: hoe dwingend is deze bepaling van paragraaf 1? `overVorm`: het beding gaat over het vormvoorschrift. Van 7:966 lid 1 en 7:969 lid 1, tweede zin, is alleen dat dwingend; van 7:972 en 7:973 alles (lezing 14). -/
@[artikel "7:974"]
def art7_974_dwang (b : Verzekeringsbepaling) (overVorm : Bool) : Verzekeringsdwang := match b.artikel, b.lid, b.zin with
  | 966, 1, _ | 969, 1, 2 => if overVorm then .volledig else .regelend
  | 972, _, _ | 973, _, _ => .volledig
  | _, _, _ => .regelend

/-- Art. 7:974 met 7:927: het gevolg van een beding dat afwijkt van bepaling `b`. Bij herverzekering en schadeverzekering geldt deze afdeling niet. Dat een sommenverzekering alleen in de gevallen van 7:964 is toegelaten, volgt uit dat artikel zelf. -/
@[artikel "7:974", artikel "7:927"]
def art7_974_beding (v : Verzekering) (b : Verzekeringsbepaling) (overVorm : Bool) (nadeelVoor : List Verzekeringsbetrokkene) : Geldigheid := if v.onderTitel && v.soort == .sommen then (art7_974_dwang b overVorm).gevolg v.nemer nadeelVoor else .geldig

/-- De bepalingen van afdeling 3, paragraaf 1, per lid, en bij 7:969 lid 1 per zin. -/
@[artikel "7:974"]
def verzekeringsafdeling3_1 : List Verzekeringsbepaling :=
  let leden (a n : Nat) := (List.range n).map fun i => ({ artikel := a, lid := i + 1 } : Verzekeringsbepaling)
  [{ artikel := 964 }, { artikel := 965 }] ++ leden 966 4 ++ leden 967 8 ++ [{ artikel := 968 }, { artikel := 969, lid := 1, zin := 1 }, { artikel := 969, lid := 1, zin := 2 }, { artikel := 969, lid := 1, zin := 3 }, { artikel := 969, lid := 2 }, { artikel := 969, lid := 3 }] ++
    leden 970 2 ++ leden 971 3 ++ leden 972 2 ++ [{ artikel := 973 }]

/-- **De tabel van 7:974.** Dwingend zijn de vorm van 7:966 lid 1 en van 7:969 lid 1, tweede zin, en 7:972 en 7:973 in hun geheel. Al het andere is regelend, ook de eis van een schriftelijke aanvaarding met toestemming: die staat in de derde zin van 7:969 lid 1, die 7:974 niet noemt. -/
theorem art7_974_tabel : let lijst (d : Verzekeringsdwang) (vorm : Bool) := (verzekeringsafdeling3_1.filter fun b => art7_974_dwang b vorm == d).map fun b => (b.artikel, b.lid, b.zin)
    lijst .volledig true = [(966, 1, 0), (969, 1, 2), (972, 1, 0), (972, 2, 0), (973, 0, 0)] ∧ lijst .volledig false = [(972, 1, 0), (972, 2, 0), (973, 0, 0)] ∧
    lijst .regelend true = [(964, 0, 0), (965, 0, 0), (966, 2, 0), (966, 3, 0), (966, 4, 0), (967, 1, 0), (967, 2, 0), (967, 3, 0), (967, 4, 0), (967, 5, 0), (967, 6, 0), (967, 7, 0), (967, 8, 0), (968, 0, 0), (969, 1, 1), (969, 1, 3), (969, 2, 0), (969, 3, 0),
      (970, 1, 0), (970, 2, 0), (971, 1, 0), (971, 2, 0), (971, 3, 0)] := by decide +kernel

/-- **Een polis waarin staat dat een telefoontje genoeg is om een begunstigde aan te wijzen, of dat ook de moordenaar wordt betaald, is op dat punt nietig, wie er ook voordeel van heeft.** Dat geldt ook voor een bedrijf als verzekeringnemer. Dat een aanwijzing nooit door overlijden vervalt, mogen zij wel afspreken. -/
theorem art7_974_telefoon (n : List Verzekeringsbetrokkene) (f : Bool) : let leven : Verzekering := { soort := .sommen, levenOfGezondheid := true }
    art7_974_beding leven { artikel := 966, lid := 1 } true n = .nietig ∧ art7_974_beding leven { artikel := 966, lid := 1 } false n = .geldig ∧ art7_974_beding leven { artikel := 973 } f n = .nietig ∧ art7_974_beding { leven with nemer := ⟨true, true⟩ } { artikel := 972, lid := 1 } f n = .nietig ∧
    art7_974_beding leven { artikel := 967, lid := 1 } f n = .geldig ∧ art7_974_beding { leven with herverzekering := true } { artikel := 973 } f n = .geldig ∧ art7_974_beding { leven with soort := .schade } { artikel := 973 } f n = .geldig := by cases f <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## De begunstiging in het huwelijk en in het erfrecht (Boek 1, Boek 4 en art. 7:188) -/

/-- De aanwijzing op dag `op` als begunstiging van art. 7:188: zij "is aanvaard of kan worden aanvaard" als de derde dan gerechtigde is. `nakoming`: zij dient om een andere verbintenis dan uit schenking na te komen. -/
@[artikel "7:188" 1, artikel "7:969" 1]
def Derdenaanwijzing.alsBegunstiging (a : Derdenaanwijzing) (v : Polisverloop) (op : Dag) (uitkering : Nat) (nakoming : Bool) : Begunstiging := { aanvaardOfAanvaardbaar := (a.positie v op).gerechtigde, nakomingAndereVerbintenis := nakoming, uitkering := uitkering }

/-- De aanwijzing in een polis als gift die pas bij de dood wordt uitgevoerd (art. 4:126 lid 2 onder b). Alleen als de uitkering verschuldigd werd door het overlijden van de verzekeringnemer: hij was dus ook de verzekerde. -/
@[artikel "4:126" 2, artikel "7:965", artikel "7:188" 1]
def Sommenpolis.alsGiftBijDode (p : Sommenpolis) (a : Derdenaanwijzing) (op : Dag) (uitkering : Nat) (nakoming : Bool) : GiftBijDode :=
  .verzekering (a.alsBegunstiging p.verloop op uitkering nakoming).isGift (p.verloop.opeisbaarDoorDood && p.verloop.verzekerdeOverledenOp.isSome && p.verzekerde == p.nemer)

/-- **Wie zijn vriendin via een polis op zijn eigen leven € 100.000 nalaat, doet voor zijn kinderen en schuldeisers hetzelfde als met een legaat** (4:126). Dat geldt niet als de polis op het leven van een ander liep, als zij er een schuld mee krijgt betaald of als haar aanwijzing is weggevallen.
Werd de helft van de premies uit de huwelijksgemeenschap betaald, dan vergoedt hij die € 50.000 (1:96a). -/
theorem art7_966_en_4_126 : let v : Polisverloop := { verzekerdeOverledenOp := some 50, opeisbaarOp := some 50 }; let a := voorbeeldaanwijzing; let p : Sommenpolis := { derden := [a], verloop := v }; let legaat (p : Sommenpolis) (a : Derdenaanwijzing) (n : Bool) := (p.alsGiftBijDode a 60 100000 n).bedragAlsLegaat 100000 0
    legaat p a false = 100000 ∧ legaat { p with verzekerde := 5 } a false = 0 ∧ legaat p a true = 0 ∧ legaat p { a with overledenOp := some 20 } false = 0 ∧ legaat { p with verloop := { v with opeisbaarDoorDood := false } } a false = 0 ∧ legaat { p with verloop := {} } a false = 0 ∧
    art1_96a_vergoeding v.opeisbaarDoorDood (a.alsBegunstiging v 60 100000 false).isGift 100000 50 100 = 50000 ∧ art1_96a_vergoeding v.opeisbaarDoorDood (a.alsBegunstiging v 60 100000 true).isGift 100000 50 100 = 0 := by decide +kernel

/-- Art. 1:87 lid 3 onder c met 7:968: is de begunstiging op dag `op` onherroepelijk, dan telt voor de vergoeding tussen echtgenoten de waarde op het moment waarop zij dat werd. -/
@[artikel "1:87" 3, artikel "7:968"]
def Derdenaanwijzing.vervreemding87 (a : Derdenaanwijzing) (v : Polisverloop) (op : Dag) (waardeToen : Nat) : Option Vervreemding87 := if (a.onherroepelijkOp v).any (· ≤ op) then some (.begunstigingOnherroepelijk waardeToen) else none

/-- **Zodra de begunstigde aanvaardt, staat de vergoeding aan de andere echtgenoot vast.** Die betaalde de helft van de polis; zij was bij de aanvaarding € 600 waard en later € 1000. Tot de aanvaarding deelt de ander nog in de stijging. -/
theorem art7_968_en_1_87 : let b := some (Polisverklaring.brief 20); let a := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let polis (op : Dag) : Vergoedingsgoed := { geheel := 400, waardeNu := 1000, vervreemding := a.vervreemding87 {} op 600 }
    (polis 20).vergoeding 200 = 300 ∧ (polis 19).vergoeding 200 = 500 ∧ voorbeeldaanwijzing.vervreemding87 {} 20 600 = none := by decide

/-- **Een grote begunstiging die de begunstigde al tijdens het leven kan aanvaarden, vraagt de toestemming van de andere echtgenoot (1:88 lid 4), al wordt zij pas na de dood uitgekeerd.** Zolang de aanwijzing er is, kan dat met medewerking van de verzekeringnemer. Is zij weggevallen, dan niet. -/
theorem art7_969_en_1_88 (gebruikelijk : Bool) : let b := some (Polisverklaring.brief 20); let a := voorbeeldaanwijzing; let nodig (a : Derdenaanwijzing) := (Handeling88.gift gebruikelijk true (a.positie {} 20).gerechtigde).toestemmingNodig .gehuwd none
    nodig a = !gebruikelijk ∧ nodig { a with aanvaarding := b, toestemmingNemer := b } = !gebruikelijk ∧ nodig { a with herroeping := b } = false := by cases gebruikelijk <;> decide

/-- **Staat de begunstiging vast, dan kan de vereffenaar van de nalatenschap de polis niet meer voor de schuldeisers gebruiken** (4:215 lid 5). Was de verzekeringnemer niet de verzekerde en had de begunstigde niet aanvaard, dan kan het nog wel. -/
theorem art7_968_en_4_215 : let b := some (Polisverklaring.brief 20); let a := voorbeeldaanwijzing; let rol (a : Derdenaanwijzing) (v : Polisverloop) := art4_215_lid5_rol (a.onherroepelijkOp v).isSome false false "curator"
    rol a {} = some "vereffenaar" ∧ rol { a with aanvaarding := b, toestemmingNemer := b } {} = none ∧ rol a { verzekerdeOverledenOp := some 50 } = none := by decide

end Wetgeving.BurgerlijkWetboek
