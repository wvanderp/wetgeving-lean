import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 10, afdeling 1 en 2: het goederenrecht van zaken (art. 10:126 t/m 10:133)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Waar de aangewezen staat Nederland is, rekenen de regels met Boek 3; wat een vreemd recht zegt, is invoer. Het Haags Trustverdrag, Richtlijn
2014/60/EU en het Verdrag van Chicago hebben geen regels.

Gekozen lezingen:
- Art. 10:128 lid 2: "niet zijn werking verliest" is invoer; de keuze heeft alleen gevolg bij een werkelijke invoer in die staat, en anders
  geldt lid 1.
- Art. 10:130: onverenigbaarheid bij uitoefening is een oordeel (invoer).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:126 lid 1: een rechtshandeling onder buitenlands recht die strekt tot een door Nederlands recht beheerste overdracht aan de trustee van
een trust (art. 10:142), is niet ongeldig als titel op de enkele grond dat zij tot zekerheid strekt of het goed niet in het vermogen van de
verkrijger moet vallen. De andere eisen van art. 3:84 blijven gelden. -/
@[artikel "10:126" 1]
def art10_126_titel (aanTrustee buitenlandsRecht : Bool) (t : Overdrachtstitel) : Overdrachtstitel :=
  if aanTrustee && buitenlandsRecht then { t with totZekerheidOfZonderVermogensstrekking := false } else t

/-- **Het fiduciaverbod van art. 3:84 lid 3 wijkt voor de trust,** de andere gebreken niet. -/
theorem art10_126_fiducia :
    let t : Overdrachtstitel := { totZekerheidOfZonderVermogensstrekking := true }
    t.geldig = false ∧ (art10_126_titel true true t).geldig = true ∧ (art10_126_titel false true t).geldig = false ∧
    (art10_126_titel true false t).geldig = false ∧ (art10_126_titel true true { t with voldoendeBepaald := false }).geldig = false := by
  decide +kernel

/-- Art. 10:126 lid 2: de titel laat Richtlijn 2014/60/EU en de uitvoering ervan onverlet. `richtlijn`: wat zij meebrengen. -/
@[artikel "10:126" 2]
def art10_126_lid2_voorrang {α : Type} (richtlijn : Option α) (titel : α) : α := art10_1_voorrang richtlijn titel

theorem art10_126_lid2 : art10_126_lid2_voorrang (some "R") "T" = "R" ∧ art10_126_lid2_voorrang none "T" = "T" := by decide

/-- Waar een zaak of vervoermiddel voor art. 10:127 staat. -/
inductive Zaakligging where
  /-- Lid 1: een zaak, op het grondgebied van de staat. -/
  | gewoon (gebied : Staat)
  /-- Lid 2: een teboekstaand schip. -/
  | schip (teboek : Staat)
  /-- Lid 3: een teboekstaand of in een nationaliteitsregister ingeschreven luchtvaartuig. -/
  | luchtvaartuig (register : Staat)
  deriving DecidableEq, Repr

/-- Art. 10:127 lid 1 tot en met 3: het recht van de ligging, van het register van het schip of van dat van het luchtvaartuig. -/
@[artikel "10:127" 1, artikel "10:127" 2, artikel "10:127" 3]
def Zaakligging.recht : Zaakligging → Staat
  | .gewoon g => g
  | .schip t => t
  | .luchtvaartuig r => r

/-- Art. 10:127 lid 4 onder a: dat recht bepaalt of de zaak onroerend is; naar Nederlands recht art. 3:3. -/
@[artikel "10:127" 4]
def art10_127_onroerend (l : Zaakligging) (o : Object) (volgensVreemdRecht : Bool) : Bool :=
  if l.recht = nederland then art3_3_onroerend o else volgensVreemdRecht

/-- Art. 10:127 lid 4 onder b: wat bestanddeel is; naar Nederlands recht art. 3:4. -/
@[artikel "10:127" 4]
def art10_127_bestanddeel (l : Zaakligging) (z : Zaakverband) (volgensVreemdRecht : Bool) : Bool :=
  if l.recht = nederland then art3_4_bestanddeel z else volgensVreemdRecht

/-- **Ligt de zaak hier, dan beslist Boek 3,** wat een vreemd recht er ook over zegt; de registratie gaat bij een schip voor de plek waar het ligt. -/
theorem art10_127_lex (o : Object) (z : Zaakverband) (a b : Bool) :
    art10_127_onroerend (.gewoon nederland) o a = art3_3_onroerend o ∧ art10_127_bestanddeel (.schip nederland) z b = art3_4_bestanddeel z ∧
    art10_127_onroerend (.schip "F") o a = a := by
  simp [art10_127_onroerend, art10_127_bestanddeel, Zaakligging.recht, show ("F" : Staat) ≠ nederland by decide]

/-- Art. 10:127 lid 4 onder c tot en met f, en lid 6: vereisten, rechten en hun ontstaan en tenietgaan. Bij Nederlands recht is een overdracht geldig
volgens Boek 3; ook bij de overdracht of vestiging van een zakelijk recht. -/
@[artikel "10:127" 4, artikel "10:127" 6]
def art10_127_overdracht (l : Zaakligging) (o : Overdracht) (volgensVreemdRecht : Bool) : Bool :=
  if l.recht = nederland then o.geldig else volgensVreemdRecht

/-- Hier beslist art. 3:84; elders niet. -/
theorem art10_127_overdracht_lex (o : Overdracht) (v : Bool) :
    art10_127_overdracht (.gewoon nederland) o v = o.geldig ∧ art10_127_overdracht (.gewoon "F") o v = v := by
  simp [art10_127_overdracht, Zaakligging.recht, show ("F" : Staat) ≠ nederland by decide]

/-- Art. 10:127 lid 5: bepalend is het tijdstip waarop de noodzakelijke rechtsfeiten geschieden: de ligging op die dag. -/
@[artikel "10:127" 5]
def art10_127_lid5_recht (ligging : Dag → Zaakligging) (feiten : Dag) : Staat := (ligging feiten).recht

/-- **Later verplaatsen verandert niet welk recht op de verkrijging geldt.** -/
theorem art10_127_lid5_vast (lig lig' : Dag → Zaakligging) (d : Dag) (h : lig d = lig' d) :
    art10_127_lid5_recht lig d = art10_127_lid5_recht lig' d := by simp [art10_127_lid5_recht, h]

/-- Art. 10:128 lid 1 en 2: het eigendomsvoorbehoud volgt het recht van de ligging bij levering, of het overeengekomen recht van de staat van
bestemming van een uitvoerzaak, als dat recht het eigendomsrecht niet eerder laat vervallen en de zaak daar werkelijk wordt ingevoerd. -/
@[artikel "10:128" 1, artikel "10:128" 2]
def art10_128_recht (bijLevering : Staat) (bestemming : Option Staat) (voorUitvoer houdtTotBetaling ingevoerd : Bool) : Staat :=
  match bestemming with
  | some b => if voorUitvoer && houdtTotBetaling && ingevoerd then b else bijLevering
  | none => bijLevering

/-- Art. 10:128 lid 3: hetzelfde voor leasing van zaken voor gebruik in het buitenland. -/
@[artikel "10:128" 3]
def art10_128_lid3_leasing (bijLevering : Staat) (bestemming : Option Staat) (voorBuitenland houdtTotBetaling ingevoerd : Bool) : Staat :=
  art10_128_recht bijLevering bestemming voorBuitenland houdtTotBetaling ingevoerd

/-- **De keuze doet pas iets als de zaak echt aankomt.** -/
theorem art10_128_invoer : art10_128_recht "NL" (some "D") true true true = "D" ∧ art10_128_recht "NL" (some "D") true true false = "NL" ∧
    art10_128_recht "NL" (some "D") true false true = "NL" ∧ art10_128_recht "NL" (some "D") false true true = "NL" ∧
    art10_128_lid3_leasing "NL" (some "D") true true true = "D" := by decide

/-- Art. 10:129: het retentierecht ontstaat naar het recht van de onderliggende rechtsverhouding (behoudens art. 10:163 onder a) en kan alleen worden
uitgeoefend voor zover het recht van de ligging dat toelaat. Naar Nederlands recht is dat art. 3:290; `volgensOntstaansrecht`: het recht van de
verhouding geeft het; `liggingLaatToe`: de vreemde ligging staat het toe. -/
@[artikel "10:129"]
def art10_129_geldendTeMaken (verhouding ligging : Staat) (r : Retentie) (volgensOntstaansrecht liggingLaatToe : Bool) : Bool :=
  (if verhouding = nederland then r.magOpschorten else volgensOntstaansrecht) && (ligging = nederland || liggingLaatToe)

/-- **Ook een geldig retentierecht is nutteloos waar de ligging het niet duldt;** hier duldt Boek 3 het. -/
theorem art10_129_beide (r : Retentie) (a : Bool) (s : Staat) (h : s ≠ nederland) :
    art10_129_geldendTeMaken nederland nederland r a false = r.magOpschorten ∧ art10_129_geldendTeMaken nederland s r a false = false := by
  simp [art10_129_geldendTeMaken, h]

/-- Art. 10:130: verkregen rechten blijven na verplaatsing rusten, maar worden niet uitgeoefend op een wijze die met het recht van de ligging bij
de uitoefening onverenigbaar is. -/
@[artikel "10:130"]
def art10_130_uitoefenbaar (verkregenVolgensTitel : Bool) (onverenigbaarMetLigging : Bool) : Bool :=
  verkregenVolgensTitel && !onverenigbaarMetLigging

/-- Rechten blijven; uitoefenen hangt van de ligging af. -/
theorem art10_130 : art10_130_uitoefenbaar true false = true ∧ art10_130_uitoefenbaar true true = false ∧
    art10_130_uitoefenbaar false false = false := by decide

/-- Art. 10:131: de gevolgen van verkrijging van een beschikkingsonbevoegde volgen het recht van de ligging bij de verkrijging; naar Nederlands recht
art. 3:86. -/
@[artikel "10:131"]
def art10_131_beschermd (liggingBijVerkrijging : Staat) (o : Overdracht) (v : Verkrijgerspositie) (volgensVreemdRecht : Bool) : Bool :=
  if liggingBijVerkrijging = nederland then o.beschermd86 v else volgensVreemdRecht

/-- Lag de zaak bij de verkrijging hier, dan gelden de voorwaarden van art. 3:86. -/
theorem art10_131_lex (o : Overdracht) (v : Verkrijgerspositie) (a : Bool) :
    art10_131_beschermd nederland o v a = o.beschermd86 v ∧ art10_131_beschermd "F" o v a = a := by
  simp [art10_131_beschermd, show ("F" : Staat) ≠ nederland by decide]

/-- Art. 10:132 lid 1: is het bezit onvrijwillig verloren en onbekend waar de zaak is, dan beheerst het recht van de ligging voor het verlies wat de
eigenaar of zijn rechtsopvolger goederenrechtelijk doet. -/
@[artikel "10:132" 1]
def art10_132_recht (onvrijwillig : Bool) (huidigeLigging : Option Staat) (voorVerlies : Staat) : Option Staat :=
  match huidigeLigging with
  | some s => some s
  | none => if onvrijwillig then some voorVerlies else none

/-- **Is de vindplaats bekend, dan telt die;** vrijwillig afgestaan valt hier niet onder. -/
theorem art10_132_lid1 : art10_132_recht true none "A" = some "A" ∧ art10_132_recht true (some "B") "A" = some "B" ∧
    art10_132_recht false none "A" = none := by decide

/-- Art. 10:132 lid 2: dekte een verzekering het verlies, dan bepaalt het recht van de verzekeringsovereenkomst of en hoe de eigendom op de
verzekeraar overgaat. -/
@[artikel "10:132" 2]
def art10_132_lid2_recht (verzekerd : Bool) (verzekeringsrecht : Staat) : Option Staat := if verzekerd then some verzekeringsrecht else none

theorem art10_132_lid2 : art10_132_lid2_recht true "V" = some "V" ∧ art10_132_lid2_recht false "V" = none := by decide

/-- Art. 10:133 lid 1 en 2: een zaak onder een internationale vervoerovereenkomst volgt het recht van de bestemming. Is het vervoer ter uitvoering
van een overeenkomst tot overdracht of vestiging die een recht aanwijst (`gekozen`), dan geldt die aanwijzing ook voor het goederenrecht. -/
@[artikel "10:133" 1, artikel "10:133" 2]
def art10_133_recht (bestemming : Staat) (verplichtOvereenkomstTotOverdracht : Bool) (gekozen : Option Staat) : Staat :=
  if verplichtOvereenkomstTotOverdracht then gekozen.getD bestemming else bestemming

/-- **De rechtskeuze in de koop reikt mee naar het goederenrecht,** anders dan in art. 10:127. -/
theorem art10_133_keuze : art10_133_recht "B" true (some "K") = "K" ∧ art10_133_recht "B" true none = "B" ∧
    art10_133_recht "B" false (some "K") = "B" := by decide

end Wetgeving.BurgerlijkWetboek
