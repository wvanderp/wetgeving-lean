import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Burgerlijk Wetboek Boek 6: onverschuldigde betaling

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:203 lid 1–3: zonder rechtsgrond kan dezelfde geldsom, hetzelfde goed
of de ongedaanmaking van een andere prestatie worden gevorderd. -/
@[artikel "6:203" 1, artikel "6:203" 2, artikel "6:203" 3]
inductive PrestatieZonderRechtsgrond where
  | goed (goed : Goed)
  | geldsom (bedrag : Nat)
  | anderePrestatie
  deriving DecidableEq

/-- Art. 6:203: teruggaaf in de vorm van de geleverde prestatie, wanneer daarvoor
geen rechtsgrond bestond. -/
@[artikel "6:203" 1, artikel "6:203" 2, artikel "6:203" 3]
def art6_203_terugvordering (rechtsgrond : Bool) (prestatie : PrestatieZonderRechtsgrond) :
    Option PrestatieZonderRechtsgrond :=
  if rechtsgrond then none else some prestatie

/-- Art. 6:204 lid 1 en 2: onzorgvuldigheid vóór het redelijkerwijs voorzien
van teruggaaf wordt niet toegerekend. De onbevoegde tussenpersoon is bevrijd
voor het deel dat hij vóór dat tijdstip aan de ander heeft doorbetaald. -/
@[artikel "6:204" 1, artikel "6:204" 2]
def art6_204_ontvanger (moestRekeningHouden onzorgvuldig onbevoegdNamensAnder : Bool)
    (doorbetaald : Nat) : Bool × Nat :=
  (moestRekeningHouden && onzorgvuldig,
    if !moestRekeningHouden && onbevoegdNamensAnder then doorbetaald else 0)

/-- Art. 6:205: de ontvanger die een onverschuldigd gegeven goed te kwader trouw
aannam is vanaf de aanvaarding zonder ingebrekestelling in verzuim. -/
@[artikel "6:205"]
def art6_205_verzuimgrond (ontvangen : Dag) (teKwaderTrouw : Bool) : List Verzuimgrond :=
  if teKwaderTrouw then [.onverschuldigdTeKwaderTrouw ontvangen] else []

/-- Bij ontvangst te kwader trouw begint het verzuim meteen. Zonder kwade trouw
volgt uit ontvangst alleen geen verzuim. -/
theorem art6_205_ontvangst (d : Dag) :
    let t (kwaad : Bool) : Tekortkoming :=
      { opeisbaar := d, oorzaak := { schuld := true }, gronden := art6_205_verzuimgrond d kwaad }
    (t true).inVerzuim d = true ∧ (t false).inVerzuim d = false := by
  simp [art6_205_verzuimgrond, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.begin_,
    Tekortkoming.openstaand, Tekortkoming.isOnmogelijk, Verzuimgrond.vanaf, Oorzaak.toerekenbaar]

/-- Art. 6:206 en 6:207: in aanvulling op fruit, kosten en schade uit Boek 3
worden aan de ontvanger te goeder trouw redelijke ontvangst- en teruggavekosten
vergoed, plus uitgaven die vóór het voorzien van teruggave anders waren uitgebleven.
Voor een verandering die hij volgens art. 3:123 wegneemt, krijgt hij geen vergoeding.
De rechter kan de vergoeding van art. 3:120 lid 2 beperken, niet die van art. 6:207.
De uitkomst is wat hij afgeeft en wat hij vergoed krijgt. -/
@[artikel "6:206", artikel "6:207"]
def art6_206_en_207_afrekening (rekening : Bezitsrekening) (teGoederTrouw : Bool)
    (kostenOntvangstTeruggave andersUitgeblevenVóórVoorzien redelijk : Nat)
    (houder : Option Houdersverhouding := none) (veranderingen : List AangebrachteVerandering := [])
    (beperking : Option Vergoedingsbeperking := none) : Nat × Nat :=
  let extra := if teGoederTrouw then min redelijk (kostenOntvangstTeruggave + andersUitgeblevenVóórVoorzien) else 0
  (rekening.afTeGeven teGoederTrouw, (art3_123_vergoeding teGoederTrouw (rekening.vergoedingenVan teGoederTrouw houder beperking) veranderingen).totaal + extra)

/-- Art. 6:208: na afstand van terugvordering en, waar nodig, geldige overdracht
op kosten van de wederpartij vervalt het recht op vergoedingen. De ontvanger
moet aan een aanbod tot zodanige overdracht meewerken. -/
@[artikel "6:208"]
def art6_208_vergoedingNaAfstand (vergoeding : Nat) (afstand overdrachtNodig aangebodenOpKostenWederpartij : Bool)
    (overdracht : Option Overdracht) : Nat × Bool :=
  let medewerken := afstand && overdrachtNodig && aangebodenOpKostenWederpartij
  let vervallen := afstand && (!overdrachtNodig || (aangebodenOpKostenWederpartij && overdracht.any (·.geldig)))
  (if vervallen then 0 else vergoeding, medewerken)

/-- Een ontvanger te goeder trouw krijgt redelijke bijkomende kosten vergoed.
Neemt hij weg wat hij aanbracht, dan vervalt de vergoeding daarvoor, maar niet die van de bijkomende kosten.
Ook te kwader trouw krijgt hij niet de keuken van 40 én het geld ervoor: van 100 blijft 60 over.
Beperkt de rechter de vergoeding uit Boek 3 tot 5, dan komt de 30 aan bijkomende kosten daar nog bij.
Bij afstand zonder de noodzakelijke overdracht blijft die aanspraak bestaan. -/
theorem art6_206_tot_208_kosten :
    let r : Bezitsrekening := { vruchtenVoorInroepen := 60, vruchtenNaInroepen := 10, kosten := 100 }
    art6_206_en_207_afrekening r true 15 25 30 = (10, 70) ∧
    art6_206_en_207_afrekening r true 15 25 30 (some ⟨20, 0⟩) = (10, 50) ∧
    art6_206_en_207_afrekening r true 15 25 30 none [⟨40, true, true, false⟩] = (10, 30) ∧
    art6_206_en_207_afrekening r false 15 25 30 = (70, 0) ∧
    art6_206_en_207_afrekening (({ kosten := 100 } : Bezitsrekening).metVerrijking 100) false 0 0 0 none [⟨40, true, true, false⟩] = (0, 60) ∧
    art6_206_en_207_afrekening r true 15 25 30 none [] (some ⟨true, 5⟩) = (10, 35) ∧
    art6_206_en_207_afrekening r true 15 25 30 (some ⟨20, 0⟩) [] (some ⟨true, 5⟩) = (10, 35) ∧
    art6_208_vergoedingNaAfstand 70 true true true none = (70, true) ∧
    art6_208_vergoedingNaAfstand 70 true false false none = (0, false) := by decide

/-- Art. 6:209: de onbekwame ontvanger hoeft alleen te restitueren voor zover de
prestatie hem werkelijk baatte of in de macht van zijn vertegenwoordiger kwam. -/
@[artikel "6:209"]
def art6_209_onbekwame (onbekwaam : Bool) (verschuldigd voordeelOfBijVertegenwoordiger : Nat) : Nat :=
  art6_276_onbekwame onbekwaam verschuldigd voordeelOfBijVertegenwoordiger

/-- Art. 6:210 lid 1 en 2: ook een prestatie die geen goed geeft kan ongedaan
worden gemaakt. Wanneer dit naar haar aard niet kan, komt de waarde bij ontvangst
voor zover redelijk in de plaats bij verrijking, toerekening of toestemming
voor een tegenprestatie. -/
@[artikel "6:210" 1, artikel "6:210" 2]
def art6_210_vervangendeWaarde (naarAardNietOngedaan verrijkt toerekenbaar ingestemdMetTegenprestatie : Bool)
    (waardeBijOntvangst redelijkMaximum : Nat) : Nat :=
  if naarAardNietOngedaan && (verrijkt || toerekenbaar || ingestemdMetTegenprestatie) then
    min waardeBijOntvangst redelijkMaximum
  else 0

/-- Een ontvanger die een tegenprestatie had toegezegd kan voor een niet
ongedaan te maken dienst moeten betalen. De vergoeding is ook dan begrensd door
wat redelijk is, en voor een onbekwame door het daadwerkelijk verkregen voordeel. -/
theorem art6_209_en_210_dienst :
    let waarde := art6_210_vervangendeWaarde true false false true 1000 800
    waarde = 800 ∧ art6_209_onbekwame true waarde 300 = 300 ∧
    art6_210_vervangendeWaarde true false false false 1000 800 = 0 ∧
    art6_210_vervangendeWaarde false true true true 1000 800 = 0 := by decide

/-- Art. 6:211 lid 1: bij een nietige overeenkomst kan ook teruggaaf van de
tegenprestatie zijn uitgesloten als de prestatie niet ongedaan kan worden
gemaakt, ook niet in rechte mag worden gewaardeerd en teruggaaf onredelijk is. -/
@[artikel "6:211" 1]
def art6_211_terugvorderingUitgesloten (nietigeOvereenkomst nietOngedaanTeMaken
    magNietInGeldWordenGewaardeerd strijdRedelijkheidEnBillijkheid : Bool) : Bool :=
  nietigeOvereenkomst && nietOngedaanTeMaken && magNietInGeldWordenGewaardeerd && strijdRedelijkheidEnBillijkheid

/-- Art. 6:211 lid 2 met art. 3:84: als terugvordering is uitgesloten op grond van
lid 1, tast de nietigheid van de overeenkomst op zichzelf de overdracht niet aan.
De overige goederenrechtelijke vereisten blijven gelden. -/
@[artikel "6:211" 2]
def art6_211_overdrachtGeldig (o : Overdracht) (terugvorderingUitgesloten : Bool) : Bool :=
  if terugvorderingUitgesloten && o.titel.geldigheid == .nietig then
    ({ o with titel := { o.titel with geldigheid := .geldig } } : Overdracht).geldig
  else o.geldig

/-- De uitzondering op het causale stelsel kan bij geldige levering de
overdracht redden, maar herstelt geen ontbrekende beschikkingsbevoegdheid. -/
theorem art6_211_geenGebrekkigeLevering :
    let o : Overdracht := { goed := voorbeeldFiets, titel := { geldigheid := .nietig }, levering := .bezitsverschaffing }
    let uitzondering := art6_211_terugvorderingUitgesloten true true true true
    o.geldig = false ∧ art6_211_overdrachtGeldig o uitzondering = true ∧
    art6_211_overdrachtGeldig { o with bevoegd := false } uitzondering = false := by decide

/-- Voorafgaand aan voorzienbare teruggaaf wordt onzorgvuldigheid niet
toegerekend en mag een onbevoegde tussenpersoon het doorbetaalde bedrag
in mindering brengen. Vanaf het voorzienbare tijdstip gelden die gevolgen niet. -/
theorem art6_204_doorbetaling :
    art6_204_ontvanger false true true 300 = (false, 300) ∧
    art6_204_ontvanger true true true 300 = (true, 0) ∧
    art6_204_ontvanger false true false 300 = (false, 0) := by decide

end Wetgeving.BurgerlijkWetboek
