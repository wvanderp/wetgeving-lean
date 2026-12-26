import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Kantonrechter
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Rechtsmiddelen

/-!
# Wetboek van Strafvordering, Boek 3, titel II: hoger beroep van uitspraken (art. 404–426)

De termijn zelf (art. 408 lid 1 en 2) staat in `Boek3.Rechtsmiddelen`. Titel I (verzet tegen einduitspraken) is leeg.

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Feitsoort jaar maand)

/-- Een einduitspraak, met wat telt voor de vraag of een rechtsmiddel openstaat (art. 404, 410a en 427). -/
@[artikel "404" 1, artikel "404" 2, artikel "427" 1, artikel "427" 2]
structure Rechtsmiddelzaak where
  soort : Feitsoort
  /-- Vrijgesproken van de gehele tenlastelegging. -/
  geheelVrijgesproken : Bool := false
  /-- Art. 9a Sr: geen straf of maatregel. -/
  geenStraf : Bool := false
  /-- De geldboetes samen, in euro, als er niets anders is opgelegd. -/
  alleenBoete : Option Nat := none
  /-- Lid 3: verstek, niet in persoon opgeroepen en niet anderszins vooraf bekend met de zitting. -/
  verstekOnbekend : Bool := false
  /-- Lid 3, laatste zin: binnen zes weken na zijn verzet rechtsgeldig opgeroepen. -/
  opgeroepenNaVerzet : Bool := false
  /-- Een overtreding van een verordening van provincie, gemeente, waterschap of openbaar lichaam. -/
  verordening : Bool := false
  deriving DecidableEq, Repr

/-- Geen straf, of alleen boete tot een bedrag (art. 404 lid 2 en 427 lid 2 onder a en b). -/
@[artikel "404" 2, artikel "427" 2]
def Rechtsmiddelzaak.gering (z : Rechtsmiddelzaak) (grens : Nat) : Bool := z.geenStraf || z.alleenBoete.any (fun b => decide (b ≤ grens))

/-- **Art. 404 lid 1–3 en 5: staat hoger beroep open?** De verdachte niet als hij geheel is vrijgesproken. Bij overtredingen niet zonder straf of met
hoogstens € 50 boete, behalve voor de verdachte die van de zitting niet wist. Bij gevoegde zaken wordt dit per zaak bekeken (lid 5). -/
@[artikel "404" 1, artikel "404" 2, artikel "404" 3, artikel "404" 5]
def Rechtsmiddelzaak.hogerBeroep (z : Rechtsmiddelzaak) (doorVerdachte : Bool) : Bool :=
  !(doorVerdachte && z.geheelVrijgesproken) &&
    (z.soort == .misdrijf || !z.gering 50 || (doorVerdachte && z.verstekOnbekend && !z.opgeroepenNaVerzet))

/-- Art. 404 lid 4: rechtstreeks cassatie tegen een vonnis waartegen geen hoger beroep openstaat: alleen bij een verordening. -/
@[artikel "404" 4]
def Rechtsmiddelzaak.sprongcassatie (z : Rechtsmiddelzaak) (doorVerdachte : Bool) : Bool :=
  z.soort == .overtreding && z.gering 50 && !z.hogerBeroep doorVerdachte && z.verordening

/-- **Een boete van € 50 voor een overtreding van de APV gaat niet naar het hof, maar wel rechtstreeks naar de Hoge Raad**; dezelfde boete voor een
overtreding uit de wet is meteen definitief. -/
theorem art404_apv : ({ soort := .overtreding, alleenBoete := some 50, verordening := true } : Rechtsmiddelzaak).sprongcassatie true = true ∧
    ({ soort := .overtreding, alleenBoete := some 50 } : Rechtsmiddelzaak).sprongcassatie true = false := by decide

/-- Tegen elke uitspraak over een misdrijf kan de officier in beroep, ook tegen vrijspraak. -/
theorem art404_officierMisdrijf (z : Rechtsmiddelzaak) (h : z.soort = .misdrijf) : z.hogerBeroep false = true := by
  simp [Rechtsmiddelzaak.hogerBeroep, h]

/-- Art. 406: tegen een tussenbeslissing alleen tegelijk met de einduitspraak, behalve over gevangenhouding, gevangenneming en de opheffing daarvan. -/
@[artikel "406" 1, artikel "406" 2]
def art406_apart (overVoorlopigeHechtenis : Bool) : Bool := overVoorlopigeHechtenis

/-- Art. 407: het beroep geldt het hele vonnis; bij gevoegde zaken kan het tot een of meer zaken worden beperkt. -/
@[artikel "407" 1, artikel "407" 2]
def art407_beperken (gevoegdeZaken : Bool) (totHeleZaken : Bool) : Bool := gevoegdeZaken && totHeleZaken

/-! ## De termijn: vanaf de uitspraak of vanaf bekendheid (art. 408) -/

/-- Wat telt voor het begin van de termijn (art. 408 lid 1, 3 en 4 en 432 lid 1 en 3). -/
@[artikel "408" 1, artikel "408" 4, artikel "432" 1, artikel "432" 3]
structure Termijnbegin where
  bekendheid : Zittingsbekendheid := {}
  /-- d: binnen zes weken na verzet (of, in cassatie, na het hoger beroep) rechtsgeldig betekend. -/
  snelBetekend : Bool := false
  /-- d: een onvoorwaardelijke vrijheidsbeneming van meer dan zes maanden. -/
  langeVrijheidsbeneming : Bool := false
  /-- Lid 4: geschorst voor onbepaalde tijd zonder oproeping in persoon voor de nadere zitting: dan telt de bekendheid met die zitting. -/
  nadereZitting : Option Zittingsbekendheid := none
  deriving DecidableEq, Repr

/-- Art. 408 lid 1, 2 en 4 en 432 lid 1, 2 en 3: loopt de termijn vanaf de uitspraak? -/
@[artikel "408" 1, artikel "408" 2, artikel "408" 4, artikel "432" 1, artikel "432" 2, artikel "432" 3]
def Termijnbegin.vanafUitspraak (t : Termijnbegin) : Bool :=
  match t.nadereZitting with
  | some n => n.aanwezig || n.anderszinsBekend
  | none => t.bekendheid.bekend || (t.snelBetekend && !t.langeVrijheidsbeneming)

/-- Art. 408 lid 3: een afschrift volgens art. 45b Overleveringswet zet de termijn van lid 2 niet in gang. -/
@[artikel "408" 3]
def art408_bekendDoor (omstandigheid : Bool) (afschriftOverleveringswet : Bool) : Bool := omstandigheid && !afschriftOverleveringswet

/-- **Wie op de eerste zitting was, kan na een schorsing voor onbepaalde tijd toch laat in beroep**: is hij voor de vervolgzitting niet in persoon
opgeroepen en wist hij daar niet van, dan loopt de termijn pas vanaf de bekendheid met de uitspraak. -/
theorem art408_onbepaaldeSchorsing (t : Termijnbegin) (h : t.nadereZitting = some {}) : t.vanafUitspraak = false := by
  simp [Termijnbegin.vanafUitspraak, h]

/-! ## Schriftuur en verlofstelsel (art. 408a–410a) -/

/-- Art. 408a: wie in persoon of door een gemachtigde beroep instelt, kan meteen een oproeping krijgen. -/
@[artikel "408a"]
def art408a_meteenOproepen (inPersoonOfGemachtigde : Bool) : Bool := inPersoonOfGemachtigde

/-- Art. 409: de stukken gaan pas naar het hof als de verdachte het beroep van de officier kent; na een vrijspraak buiten zijn weten alleen na
betekening in persoon. -/
@[artikel "409" 1, artikel "409" 2, artikel "409" 3, artikel "409" 4]
def art409_inzenden (alleenOfficier vrijspraakBuitenWeten betekend betekendInPersoon eigenTermijnOpen : Bool) : Bool :=
  !alleenOfficier || (if vrijspraakBuitenWeten then betekendInPersoon else betekend && (betekendInPersoon || !eigenTermijnOpen))

/-- Art. 410 lid 1: de laatste dag voor een schriftuur met grieven: veertien dagen na het instellen. -/
@[artikel "410" 1, artikel "410" 2]
def art410_schriftuurTot (ingesteld : Dag) : Dag := uitersteDag ingesteld 14

/-- Art. 410 lid 1 en 4: moet er een schriftuur komen? De officier altijd; de verdachte alleen in een zaak van art. 410a, behalve bij verstek buiten zijn
weten. -/
@[artikel "410" 1, artikel "410" 4]
def art410_verplicht (doorOfficier zaak410a verstekBuitenWeten : Bool) : Bool := doorOfficier || (zaak410a && !verstekBuitenWeten)

/-- Art. 410 lid 3, 414 lid 2 en 418 lid 2–3: wanneer mag een getuige worden geweigerd omdat horen niet noodzakelijk is? Als hij al is gehoord na een
berechting op tegenspraak, of als de verdachte hem niet bij schriftuur opgaf. -/
@[artikel "410" 3, artikel "414" 2, artikel "418" 1, artikel "418" 2, artikel "418" 3]
def art418_noodzaakcriterium (eersteAanlegTegenspraak alGehoord verdachteInBeroep bijSchriftuurOpgegeven : Bool) : Bool :=
  (eersteAanlegTegenspraak && alGehoord) || (verdachteInBeroep && !bijSchriftuurOpgegeven)

/-- Art. 410a lid 1: geldt het verlofstelsel? Alleen overtredingen of misdrijven tot en met vier jaar (`strafmaximum` in dagen), en alleen boete tot
en met € 500. -/
@[artikel "410a" 1]
def Rechtsmiddelzaak.verlofNodig (z : Rechtsmiddelzaak) (strafmaximum : Nat) : Bool :=
  (z.soort == .overtreding || decide (strafmaximum ≤ jaar 4)) && z.alleenBoete.any (fun b => decide (b ≤ 500))

/-- Art. 410a lid 2: behandeling is altijd vereist bij verstek buiten zijn weten, maar niet bij de kantonrechter of na oproeping binnen zes weken na
verzet. -/
@[artikel "410a" 2]
def Rechtsmiddelzaak.altijdBehandelen (z : Rechtsmiddelzaak) (kantonrechter : Bool) : Bool :=
  !kantonrechter && z.verstekOnbekend && !z.opgeroepenNaVerzet

/-- Art. 410a lid 1–7: komt de zaak op een zitting van het hof? Anders blijft het beroep bij beschikking buiten behandeling, zonder cassatie. -/
@[artikel "410a" 1, artikel "410a" 2, artikel "410a" 3, artikel "410a" 4, artikel "410a" 5, artikel "410a" 6, artikel "410a" 7]
def Rechtsmiddelzaak.behandeld (z : Rechtsmiddelzaak) (strafmaximum : Nat) (kantonrechter goedeRechtsbedeling : Bool) : Bool :=
  !z.verlofNodig strafmaximum || z.altijdBehandelen kantonrechter || goedeRechtsbedeling

/-- **Wie bij de kantonrechter buiten zijn weten tot € 500 is veroordeeld, heeft geen recht op een tweede behandeling.** Art. 404 lid 3 geeft hem wel
hoger beroep, maar art. 410a lid 2 zondert de kantonrechter uit, zodat de voorzitter het kan laten liggen. -/
theorem art410a_kanton : ({ soort := .overtreding, alleenBoete := some 50, verstekOnbekend := true } : Rechtsmiddelzaak).hogerBeroep true = true ∧
    ({ soort := .overtreding, alleenBoete := some 50, verstekOnbekend := true } : Rechtsmiddelzaak).behandeld 0 true false = false := by decide

/-! ## Het rechtsgeding bij het hof (art. 411–426) -/

/-- Art. 411 lid 1–3: een enkelvoudige kamer? Eenvoudige zaak met een opgelegde straf, eerder behandeld door kanton- of politierechter, met hoogstens zes
maanden gevangenisstraf. -/
@[artikel "411" 1, artikel "411" 2, artikel "411" 3]
def art411_enkelvoudig (eenvoudig strafOpgelegd kantonOfPolitierechter : Bool) (gevangenisstraf : Nat) : Bool :=
  eenvoudig && strafOpgelegd && kantonOfPolitierechter && decide (gevangenisstraf ≤ maand 6)

/-- Art. 411 lid 4: na verwijzing geldt art. 377 lid 2 en 3; het "vierde lid" dat art. 411 ook noemt, bestaat in art. 377 niet. -/
@[artikel "411" 4]
def art411_hervatting (beidenStemmenIn : Bool) : Hervatting := art377_hervatting beidenStemmenIn

/-- Art. 411a: tussen het instellen en de zitting kan een rechter- of raadsheer-commissaris onderzoek doen. -/
@[artikel "411a" 1, artikel "411a" 2]
def art411a_onderzoek (ingesteld zittingBegonnen verzocht : Bool) : Bool := ingesteld && !zittingBegonnen && verzocht

/-- Art. 412: de voorzitter bepaalt de dag, zo mogelijk binnen acht dagen; een dagvaarding of oproeping voor een of meer van de feiten uit eerste
aanleg. -/
@[artikel "412" 1, artikel "412" 2, artikel "412" 3, artikel "412" 4]
def art412_feiten (eersteAanleg hoger : List Nat) : Bool := !hoger.isEmpty && hoger.all (eersteAanleg.contains ·)

/-- Het gerecht waarheen een zaak kan worden verwezen om haar te verenigen: van rechtbank naar rechtbank (art. 282b) en van hof naar hof (art. 419a). -/
@[artikel "419a", artikel "282b" 1]
def verenigenBij : Gerecht → Option Gerecht
  | .rechtbank => some .rechtbank
  | .gerechtshof => some .gerechtshof
  | .hogeRaad => none

/-- Art. 413: ten minste tien dagen tussen betekening en zitting; benadeelde partij en slachtoffer krijgen bericht. -/
@[artikel "413" 1, artikel "413" 2]
def art413_opTijd (betekend zitting : Dag) (verkortingGetekend : Bool) : Bool := art265_opTijd betekend zitting false verkortingGetekend

/-- Art. 414 lid 1 en 3: nieuwe getuigen en stukken mogen; het slachtoffer kan alsnog spreken als het dat eerder niet deed. -/
@[artikel "414" 1, artikel "414" 3]
def art414_spreekrecht (eerderGesproken schriftelijkGemeld : Bool) : Bool := !eerderGesproken && schriftelijkGemeld

/-- De artikelen van het wetboek die art. 415 lid 1 op het hof toepast, als bereiken van hoofdnummers. -/
@[artikel "415" 1]
def art415_bereik (n : Nat) : Bool := (decide (268 ≤ n) && decide (n ≤ 353)) || (decide (356 ≤ n) && decide (n ≤ 366))

/-- Art. 415 lid 1 slaat art. 354, 354a en 355 over (gegevens, eerdere strafbeschikking, stukken na verstek), en art. 314a. **Art. 415 lid 3 noemt een "zesde
lid" van art. 258; dat heeft er maar drie.** -/
@[artikel "415" 1, artikel "415" 3]
theorem art415_nietVanToepassing : art415_bereik 354 = false ∧ art415_bereik 355 = false ∧ art415_bereik 359 = true := by decide

/-- **Een zaak in hoger beroep kan niet terug naar een rechtbank om daar met een andere te worden verenigd.** Art. 282b geldt bij het hof via art. 415, en
art. 419a maakt van de andere rechtbank een ander hof. -/
theorem art419a_zelfdeAanleg (g h : Gerecht) (v : verenigenBij g = some h) : h = g ∧ art415_bereik 282 = true := by
  refine ⟨?_, by decide⟩
  cases g <;> simp_all [verenigenBij]

/-- Art. 415 lid 2: het hof richt zich op de ingebrachte bezwaren en op wat verder nodig is. -/
@[artikel "415" 2]
def art415_onderzoek (bezwaar nodig : Bool) : Bool := bezwaar || nodig

/-- Art. 416: kan het beroep zonder onderzoek niet-ontvankelijk worden verklaard? De verdachte zonder schriftuur én zonder mondelinge bezwaren; de
officier al zonder schriftuur, ook als de advocaat-generaal mondeling toelicht. -/
@[artikel "416" 1, artikel "416" 2, artikel "416" 3]
def art416_nietOntvankelijk (doorOfficier schriftuur mondeling : Bool) : Bool := !schriftuur && (doorOfficier || !mondeling)

/-- Mondelinge bezwaren redden wel de verdachte, niet de officier. -/
theorem art416_verschil : art416_nietOntvankelijk false false true = false ∧ art416_nietOntvankelijk true false true = true := by decide

/-- Art. 417: wat in eerste aanleg is voorgelezen telt als voorgelezen, tenzij de verdachte binnen redelijke grenzen herhaling vraagt. -/
@[artikel "417" 1, artikel "417" 2]
def art417_opnieuwVoorlezen (verzocht redelijkeGrenzen : Bool) : Bool := verzocht && redelijkeGrenzen

/-- Art. 419 en 420: meineed op de zitting van het hof gaat naar de rechtbank van eerste aanleg; onderzoek doet een rechter- of raadsheer-commissaris. -/
@[artikel "419", artikel "420" 1, artikel "420" 2, artikel "420" 3, artikel "420" 4]
def art419_bevoegd (rechtbankEersteAanleg : Bool) : Bool := rechtbankEersteAanleg

/-- De benadeelde partij in hoger beroep (art. 421), in euro. -/
@[artikel "421" 1, artikel "421" 2, artikel "421" 3]
structure VorderingHogerBeroep where
  gevoegdInEersteAanleg : Bool
  gevorderd : Nat
  toegewezen : Nat
  /-- Lid 3: opnieuw gevoegd voor het afgewezen deel, met dit totaal. -/
  opnieuw : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 421 lid 1–3: over welk bedrag beslist het hof? Het toegewezen deel loopt vanzelf door; meer vraagt een nieuwe voeging, tot de eerste vordering. -/
@[artikel "421" 1, artikel "421" 2, artikel "421" 3]
def VorderingHogerBeroep.omvang (v : VorderingHogerBeroep) : Nat :=
  if !v.gevoegdInEersteAanleg then 0
  else match v.opnieuw with
    | none => v.toegewezen
    | some b => max v.toegewezen (min b v.gevorderd)

/-- **In hoger beroep kan het slachtoffer nooit meer vragen dan in eerste aanleg.** -/
theorem art421_plafond (v : VorderingHogerBeroep) (h : v.toegewezen ≤ v.gevorderd) : v.omvang ≤ v.gevorderd := by
  unfold VorderingHogerBeroep.omvang
  split
  · exact Nat.zero_le _
  · split <;> omega

/-- Art. 421 lid 4 en 5: komt niemand in strafrechtelijk beroep, dan kan de benadeelde partij tegen afwijzing en kunnen ouders of voogd tegen toewijzing
civiel in hoger beroep, zonder griffierecht. -/
@[artikel "421" 4, artikel "421" 5]
def art421_civielBeroep (strafrechtelijkBeroep : Bool) (afgewezen oudersVeroordeeldNaVerweer : Bool) : Bool :=
  !strafrechtelijkBeroep && (afgewezen || oudersVeroordeeldNaVerweer)

/-- Wat het hof doet (art. 423 lid 1). -/
@[artikel "423" 1]
inductive Hofuitspraak where
  | bevestigen
  | deelsVernietigen
  | vernietigen
  deriving DecidableEq, Repr

/-- Art. 422: het hof bekijkt eerst de uitreiking en het beroep; daarna de vragen van art. 348 en 350, op beide onderzoeken, behalve als in eerste
aanleg alleen een stempelvonnis is gemaakt. -/
@[artikel "422" 1, artikel "422" 2]
def art422_ookEersteAanleg (stempelvonnis : Bool) : Bool := !stempelvonnis

/-- Art. 422a en 423 lid 2: wijst het hof terug? Alleen bij een formeel gebrek of een onbesliste hoofdzaak, als een partij het vraagt, of als de
verdachte er niet is en niet van de zitting wist. Anders doet het hof de zaak zelf af. -/
@[artikel "422a" 1, artikel "422a" 2, artikel "423" 1, artikel "423" 2]
def art423_terugwijzen (formeelGebrekOfHoofdzaakOnbeslist verlangd : Bool) (z : Zittingsbekendheid) : Bool :=
  formeelGebrekOfHoofdzaakOnbeslist && (verlangd || !z.bekend)

/-- Art. 423 lid 3 en 4: delen van het vernietigde vonnis overnemen mag; bij een gezamenlijke straf bepaalt het hof de straf voor de feiten die niet
in beroep zijn. -/
@[artikel "423" 3, artikel "423" 4]
def art423_strafVoorAndereFeiten (eenHoofdstraf beperktBeroep strafVernietigd : Bool) : Bool := eenHoofdstraf && beperktBeroep && strafVernietigd

/-- Art. 425 en 426: de enkelvoudige kamer doet dezelfde dag mondeling uitspraak, of schriftelijk binnen veertien dagen; op verzoek schriftelijk. -/
@[artikel "425" 1, artikel "425" 2, artikel "425" 4, artikel "425" 5, artikel "426" 1, artikel "426" 2, artikel "426" 3, artikel "426" 4, artikel "426" 5]
def art425_opTijd (v : Vonnisvorm) (gesloten uitspraak : Dag) : Bool := v.opTijd gesloten uitspraak

end Wetgeving.WetboekVanStrafvordering
