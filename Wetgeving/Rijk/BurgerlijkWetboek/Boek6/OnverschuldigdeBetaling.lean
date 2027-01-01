import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaadGevolgen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Burgerlijk Wetboek Boek 6: onverschuldigde betaling

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:203 lid 1–3: zonder rechtsgrond kan het goed zelf, een gelijk bedrag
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

/-- Art. 6:204 lid 1: wordt het de ontvanger toegerekend dat hij niet als een zorgvuldig schuldenaar voor het goed zorgde?
Niet in de periode waarin hij redelijkerwijs geen rekening met teruggave hoefde te houden. -/
@[artikel "6:204" 1]
def art6_204_lid1_toegerekend (moestRekeningHouden onzorgvuldig : Bool) : Bool := moestRekeningHouden && onzorgvuldig

/-- Een bedrag dat de onbevoegde ontvanger heeft doorbetaald aan degene namens wie hij het ontving (art. 6:204 lid 2). -/
@[artikel "6:204" 2]
structure Doorbetaling where
  bedrag : Nat
  /-- Hij moest op dat moment redelijkerwijs met teruggave rekening houden. -/
  moestRekeningHouden : Bool
  deriving DecidableEq, Repr

/-- Art. 6:204 lid 2: wat de ontvanger van een geldsom nog moet teruggeven. Ontving hij haar onbevoegd namens een ander aan wie zij niet was verschuldigd,
dan is hij bevrijd "voor zover" hij haar heeft doorbetaald toen hij met teruggave nog geen rekening hoefde te houden. Elke doorbetaling telt apart. -/
@[artikel "6:204" 2]
def art6_204_lid2_nogTerug (onbevoegdNamensAnder : Bool) (ontvangen : Nat) (doorbetalingen : List Doorbetaling) : Nat :=
  if onbevoegdNamensAnder then ontvangen - ((doorbetalingen.filter (!·.moestRekeningHouden)).map (·.bedrag)).sum else ontvangen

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

/-- Art. 6:206 en 6:207: in aanvulling op vruchten en kosten uit Boek 3
worden aan de ontvanger te goeder trouw redelijke ontvangst- en teruggavekosten
vergoed, plus uitgaven die vóór het voorzien van teruggave anders waren uitgebleven.
Voor een verandering die hij volgens art. 3:123 wegneemt, krijgt hij geen vergoeding.
De rechter kan de vergoeding van art. 3:120 lid 2 beperken, niet die van art. 6:207.
De uitkomst is wat hij afgeeft en wat hij vergoed krijgt; schade van de wederpartij staat in `art6_206_verschuldigd`. -/
@[artikel "6:206", artikel "6:207"]
def art6_206_en_207_afrekening (rekening : Bezitsrekening) (teGoederTrouw : Bool)
    (kostenOntvangstTeruggave andersUitgeblevenVóórVoorzien redelijk : Nat)
    (houder : Option Houdersverhouding := none) (veranderingen : List AangebrachteVerandering := [])
    (beperking : Option Vergoedingsbeperking := none) : Nat × Nat :=
  let extra := if teGoederTrouw then min redelijk (kostenOntvangstTeruggave + andersUitgeblevenVóórVoorzien) else 0
  (rekening.afTeGeven teGoederTrouw, (art3_123_vergoeding teGoederTrouw (rekening.vergoedingenVan teGoederTrouw houder beperking) veranderingen).totaal + extra)

/-- Schade van de wederpartij aan het goed, met wat art. 6:204 lid 1 en 3:121 erover vragen. -/
@[artikel "6:204" 1, artikel "6:206"]
structure Ontvangersschade extends Bezittersschade where
  /-- De ontvanger moest toen redelijkerwijs met teruggave rekening houden. Dat kan al voordat het goed wordt opgeëist. -/
  moestRekeningHouden : Bool := false
  /-- Hij zorgde niet als een zorgvuldig schuldenaar voor het goed. -/
  onzorgvuldig : Bool := false

/-- Art. 6:206 met art. 3:121 lid 1 en 3, en art. 6:204 lid 1: wat de ontvanger naast het goed zelf moet afgeven of betalen: de vruchten, de schade uit onrechtmatige daad, en de schade doordat hij als schuldenaar niet goed voor het goed zorgde.
Schade die op beide gronden voor zijn rekening komt, telt één keer. -/
@[artikel "6:204" 1, artikel "6:206"]
def art6_206_verschuldigd (rekening : Bezitsrekening) (teGoederTrouw : Bool) (schades : List Ontvangersschade) : Nat :=
  let alsSchuldenaar (s : Ontvangersschade) := art6_204_lid1_toegerekend s.moestRekeningHouden s.onzorgvuldig
  art3_121_lid1_verschuldigd rekening teGoederTrouw ((schades.filter (!alsSchuldenaar ·)).map (·.toBezittersschade)) + ((schades.filter alsSchuldenaar).map (·.schade)).sum

/-- **Wie weet dat het goed hem niet toekomt en het beschadigt, betaalt naast de vruchten ook de schade.** Wie te goeder trouw is, betaalt volgens art. 3:121 niet
voor schade van voordat het goed werd opgeëist, wel voor die van daarna. Zonder schade blijft over wat `art6_206_en_207_afrekening` laat afgeven. -/
theorem art6_206_schade (r : Bezitsrekening) (g : Bool) (k u m : Nat) : let daad : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩ }, op := ⟨2024, 3, 1⟩ }
    let rekening : Bezitsrekening := { vruchtenVoorInroepen := 60, vruchtenNaInroepen := 10 }
    art6_206_verschuldigd rekening false [{ daad := daad, schade := 400 }] = 470 ∧ art6_206_verschuldigd rekening true [{ daad := daad, schade := 400 }] = 10 ∧ art6_206_verschuldigd rekening true [{ daad := daad, schade := 400, naInroepen := true }] = 410 ∧
    art6_206_verschuldigd r g [] = (art6_206_en_207_afrekening r g k u m).1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp [art6_206_verschuldigd, art3_121_lid1_verschuldigd, art6_206_en_207_afrekening]

/-- **Wie een fiets te goeder trouw kreeg en later merkt dat het een vergissing was, moet er vanaf dan goed voor zorgen, ook al is zij nog niet opgeëist** (art. 6:204 lid 1). Raakt zij daarna door slordigheid beschadigd, dan betaalt hij de schade;
gebeurde het voordat hij iets hoefde te vermoeden, of was hij zorgvuldig, dan niet. Dezelfde schade telt ook na het opeisen maar één keer. -/
theorem art6_206_slordigNaVergissing : let daad : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩ }, op := ⟨2024, 2, 15⟩ }
    let schade (wist slordig opgeeist : Bool) : Ontvangersschade := { daad := daad, schade := 400, naInroepen := opgeeist, moestRekeningHouden := wist, onzorgvuldig := slordig }
    art6_206_verschuldigd {} true [schade true true false] = 400 ∧ art6_206_verschuldigd {} true [schade false true false] = 0 ∧ art6_206_verschuldigd {} true [schade true false false] = 0 ∧
    art6_206_verschuldigd {} true [schade true true true] = 400 ∧ art6_206_verschuldigd {} false [schade true true false] = 400 := by decide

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

/-- **De ontvanger moet meewerken als hem de overdracht op kosten van de ander wordt aangeboden, en pas na een geldige overdracht is hij zijn vergoeding kwijt.** Zonder aanbod, of zonder
afstand van de terugvordering, hoeft hij niets. -/
theorem art6_208_medewerken :
    let o : Overdracht := { goed := voorbeeldFiets, titel := { geldigheid := .geldig }, levering := .bezitsverschaffing }
    art6_208_vergoedingNaAfstand 70 true true false none = (70, false) ∧ art6_208_vergoedingNaAfstand 70 false true true (some o) = (70, false) ∧
    art6_208_vergoedingNaAfstand 70 true true true (some o) = (0, true) ∧ art6_208_vergoedingNaAfstand 70 true true true (some { o with bevoegd := false }) = (70, true) := by decide

/-- Art. 6:209: de onbekwame ontvanger hoeft alleen te restitueren voor zover de
prestatie hem werkelijk baatte of in de macht van zijn vertegenwoordiger kwam. -/
@[artikel "6:209"]
def art6_209_onbekwame (onbekwaam : Bool) (verschuldigd voordeelOfBijVertegenwoordiger : Nat) : Nat :=
  art6_276_onbekwame onbekwaam verschuldigd voordeelOfBijVertegenwoordiger

/-- Art. 6:210 lid 2: kan een prestatie naar haar aard niet ongedaan worden gemaakt, dan komt
de waarde bij ontvangst voor zover redelijk in de plaats bij verrijking, toerekening of
toestemming voor een tegenprestatie. -/
@[artikel "6:210" 2]
def art6_210_vervangendeWaarde (naarAardNietOngedaan verrijkt toerekenbaar ingestemdMetTegenprestatie : Bool)
    (waardeBijOntvangst redelijkMaximum : Nat) : Nat :=
  if naarAardNietOngedaan && (verrijkt || toerekenbaar || ingestemdMetTegenprestatie) then
    min waardeBijOntvangst redelijkMaximum
  else 0

/-! Art. 6:210 lid 1: "de artikelen 204-209" zijn "van overeenkomstige toepassing" op de ongedaanmaking van een prestatie die geen goed geeft. Dit zijn die regels. Waar zij over een geldsom (art. 6:204 lid 2) of een overdracht (art. 6:208) spreken, moet de prestatie zich daarvoor lenen;
bij een dienst is er niets over te dragen (`overdrachtNodig := false`). -/
attribute [artikel "6:210" 1] art6_204_lid1_toegerekend art6_204_lid2_nogTerug art6_205_verzuimgrond art6_206_en_207_afrekening art6_206_verschuldigd art6_208_vergoedingNaAfstand art6_209_onbekwame

/-- Art. 6:210 met art. 6:209: wat de ontvanger van een prestatie die niet ongedaan kan worden gemaakt, moet betalen: de waarde van lid 2, en als hij onbekwaam is niet meer dan zijn werkelijke voordeel of wat zijn vertegenwoordiger in handen kreeg. -/
@[artikel "6:210" 1, artikel "6:210" 2, artikel "6:209"]
def art6_210_verschuldigd (onbekwaam : Bool) (voordeelOfBijVertegenwoordiger : Nat) (verrijkt toerekenbaar ingestemdMetTegenprestatie : Bool) (waardeBijOntvangst redelijkMaximum : Nat) : Nat :=
  art6_209_onbekwame onbekwaam (art6_210_vervangendeWaarde true verrijkt toerekenbaar ingestemdMetTegenprestatie waardeBijOntvangst redelijkMaximum) voordeelOfBijVertegenwoordiger

/-- **Een dienst zonder rechtsgrond volgt dezelfde regels als een goed** (art. 6:210 lid 1). Ongedaanmaking kan worden gevorderd, wie te kwader trouw ontving is meteen in verzuim,
wie te goeder trouw was krijgt zijn kosten vergoed, en een onbekwame betaalt niet meer dan zijn voordeel. -/
theorem art6_210_lid1_dienst (d : Dag) (k : Nat) :
    art6_203_terugvordering false .anderePrestatie = some .anderePrestatie ∧
    Tekortkoming.inVerzuim { opeisbaar := d, oorzaak := { schuld := true }, gronden := art6_205_verzuimgrond d true } d = true ∧
    (art6_206_en_207_afrekening {} true k 0 k).2 = k ∧ (art6_206_en_207_afrekening {} false k 0 k).2 = 0 ∧
    art6_210_verschuldigd true 300 true false false 1000 800 = 300 ∧ art6_210_verschuldigd false 300 true false false 1000 800 = 800 := by
  refine ⟨rfl, (art6_205_ontvangst d).1, ?_, ?_, by decide, by decide⟩ <;>
    simp [art6_206_en_207_afrekening, Bezitsrekening.vergoedingenVan, Bezitsrekening.vergoedingen, art3_123_vergoeding, Bezittersvergoeding.totaal]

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

/-- Art. 6:211 lid 1, "voor zover": wat er van een tegenprestatie in geld van `waarde` nog kan worden teruggevorderd, als dat voor `onredelijkDeel` in strijd met redelijkheid en billijkheid zou zijn. Vooraf staat vast dat er een vordering is (art. 6:203); geldt art. 6:211 niet, dan sluit het niets uit en blijft zij heel. -/
@[artikel "6:211" 1]
def art6_211_nogTerug (nietigeOvereenkomst nietOngedaanTeMaken magNietInGeldWordenGewaardeerd : Bool) (waarde onredelijkDeel : Nat) : Nat :=
  if art6_211_terugvorderingUitgesloten nietigeOvereenkomst nietOngedaanTeMaken magNietInGeldWordenGewaardeerd (decide (0 < onredelijkDeel)) then waarde - onredelijkDeel else waarde

/-- **Is terugvragen maar voor een deel onredelijk, dan blijft de rest verschuldigd**, en wie een prestatie leverde die wel op geld is te waarderen, betaalt alles terug. -/
theorem art6_211_voorZover (w : Nat) : art6_211_nogTerug true true true 1000 600 = 400 ∧ art6_211_nogTerug true true true w 0 = w ∧ art6_211_nogTerug true true true w w = 0 ∧ art6_211_nogTerug true true false w w = w ∧ art6_211_nogTerug true false true w w = w ∧ art6_211_nogTerug false true true w w = w := by
  simp [art6_211_nogTerug, art6_211_terugvorderingUitgesloten]

/-- Art. 6:211 lid 2 met art. 3:84: als terugvordering is uitgesloten op grond van
lid 1, tast de nietigheid van de overeenkomst op zichzelf de overdracht niet aan.
De overige goederenrechtelijke vereisten blijven gelden. -/
@[artikel "6:211" 2]
def art6_211_overdrachtGeldig (o : Overdracht) (terugvorderingUitgesloten : Bool) : Bool :=
  if terugvorderingUitgesloten && o.titel.geldigheid == .nietig then
    ({ o with titel := { o.titel with geldigheid := .geldig } } : Overdracht).geldig
  else o.geldig

/-- De uitzondering op het causale stelsel kan bij geldige levering de
overdracht redden, maar herstelt geen ontbrekende beschikkingsbevoegdheid.
Is terugvordering niet uitgesloten, dan blijft de overdracht ongeldig. -/
theorem art6_211_geenGebrekkigeLevering :
    let o : Overdracht := { goed := voorbeeldFiets, titel := { geldigheid := .nietig }, levering := .bezitsverschaffing }
    let uitzondering := art6_211_terugvorderingUitgesloten true true true true
    o.geldig = false ∧ art6_211_overdrachtGeldig o uitzondering = true ∧
    art6_211_overdrachtGeldig { o with bevoegd := false } uitzondering = false ∧
    art6_211_overdrachtGeldig o false = false := by decide

/-- **Wie geld onbevoegd voor een ander aannam, is alleen bevrijd voor wat hij doorbetaalde voordat hij teruggave moest verwachten.** Van € 300 ging er 200 op tijd
door en 100 daarna: die 100 moet hij teruggeven. Wie voor zichzelf ontving, geeft alles terug. Ook onzorgvuldigheid telt pas vanaf dat moment. -/
theorem art6_204_doorbetaling :
    art6_204_lid2_nogTerug true 300 [⟨200, false⟩, ⟨100, true⟩] = 100 ∧ art6_204_lid2_nogTerug true 300 [⟨300, false⟩] = 0 ∧
    art6_204_lid2_nogTerug true 300 [⟨300, true⟩] = 300 ∧ art6_204_lid2_nogTerug false 300 [⟨300, false⟩] = 300 ∧
    art6_204_lid1_toegerekend false true = false ∧ art6_204_lid1_toegerekend true true = true ∧ art6_204_lid1_toegerekend true false = false := by decide

end Wetgeving.BurgerlijkWetboek
