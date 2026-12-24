import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.HogeRaad

/-!
# Wetboek van Strafvordering, Boek 1, titel I, zesde afdeling: behandeling door de raadkamer (art. 21–25)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 21 lid 1: beslist de raadkamer? Niet als de wet de beslissing op de terechtzitting voorschrijft, als zij daar ambtshalve
wordt genomen, of als vordering, verzoek of voordracht daar is gedaan. -/
@[artikel "21" 1]
def art21_lid1_raadkamer (terechtzittingVoorgeschreven ambtshalveOpZitting opZittingGedaan : Bool) : Bool :=
  !terechtzittingVoorgeschreven && !ambtshalveOpZitting && !opZittingGedaan

/-- Een zaak in raadkamer, voor het aantal rechters (art. 21 lid 2, 5 en 6). -/
@[artikel "21"]
structure Raadkamerzaak where
  gerecht : Gerecht
  /-- Lid 5: van eenvoudige aard. -/
  eenvoudig : Bool := false
  kantonrechter : Bool := false
  /-- Lid 5: beroep tegen een beschikking van de rechter-commissaris. -/
  beroepTegenRechterCommissaris : Bool := false
  /-- Lid 5: vordering tot gevangenhouding of gevangenneming (art. 65, 66 lid 3, laatste volzin, of 66a). -/
  gevangenhoudingOfGevangenneming : Bool := false
  /-- Lid 6: verband met een zaak van art. 411 lid 2. -/
  enkelvoudigeAppelzaak : Bool := false
  /-- Lid 6: vordering tot verlenging van de gevangenhouding (art. 75 lid 1). -/
  verlengingGevangenhouding : Bool := false
  /-- Lid 2 onder c: art. 75 lid 3 Wet op de rechterlijke organisatie. -/
  hogeRaadDrieLeden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 21 lid 5: moet de meervoudige kamer van de rechtbank beslissen? -/
@[artikel "21" 5]
def Raadkamerzaak.meervoudigVerplicht (z : Raadkamerzaak) : Bool :=
  z.beroepTegenRechterCommissaris || z.gevangenhoudingOfGevangenneming

/-- Art. 21 lid 2, 5 en 6: kan of moet één rechter beslissen? -/
@[artikel "21" 5, artikel "21" 6]
def Raadkamerzaak.enkelvoudigMogelijk (z : Raadkamerzaak) : Bool :=
  match z.gerecht with
  | .rechtbank => z.kantonrechter || (z.eenvoudig && !z.meervoudigVerplicht)
  | .gerechtshof => z.enkelvoudigeAppelzaak || z.verlengingGevangenhouding
  | .hogeRaad => false

/-- Art. 21 lid 2 en 7: het aantal leden; bij de Hoge Raad volgens art. 75 Wet op de rechterlijke organisatie. `verwezen`: de enkelvoudige kamer verwees de zaak naar de meervoudige. -/
@[artikel "21" 2, artikel "21" 7]
def Raadkamerzaak.leden (z : Raadkamerzaak) (verwezen : Bool := false) : Nat :=
  match z.gerecht with
  | .hogeRaad => (WetOpDeRechterlijkeOrganisatie.HRZaak.gewoon z.hogeRaadDrieLeden false).leden
  | _ => if z.enkelvoudigMogelijk && !verwezen then 1 else 3

/-- **Over gevangenhouding beslissen bij de rechtbank drie rechters, over verlenging in hoger beroep kan één raadsheer
beslissen.** -/
theorem art21_verlengingLichter :
    ({ gerecht := .rechtbank, eenvoudig := true, gevangenhoudingOfGevangenneming := true } : Raadkamerzaak).leden = 3 ∧
    ({ gerecht := .gerechtshof, verlengingGevangenhouding := true } : Raadkamerzaak).leden = 1 := by decide

/-- Een lid dat vooraf in de zaak onderzoek deed (art. 21 lid 4). -/
@[artikel "21" 4]
structure Vooronderzoeker where
  /-- Als rechter- of raadsheer-commissaris heeft hij enig onderzoek verricht. -/
  verrichtteOnderzoek : Bool
  /-- Het onderzoek vond uitsluitend plaats op grond van art. 316 lid 2, en hij kan ook aan de zitting deelnemen. -/
  alleenNaVerwijzing316 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 21 lid 3 en 4: mag hij in de raadkamer zitten? Zo niet, dan is de behandeling nietig. Is de zitting begonnen, dan
bestaat de raadkamer zo veel mogelijk uit de zittingsrechters. -/
@[artikel "21" 3, artikel "21" 4]
def Vooronderzoeker.magDeelnemen (v : Vooronderzoeker) : Bool := !v.verrichtteOnderzoek || v.alleenNaVerwijzing316

/-- Waarom een openbare behandeling geheel of deels achter gesloten deuren plaatsvindt (art. 22 lid 2). -/
@[artikel "22" 2]
inductive GeslotenDeuren where
  | goedeZeden | openbareOrde | veiligheidStaat | belangMinderjarigen | persoonlijkeLevenssfeer
  /-- Openbaarheid zou de goede rechtspleging ernstig schaden, naar het oordeel van de rechtbank. -/
  | goedeRechtspleging
  deriving DecidableEq, Repr

/-- Art. 22 lid 1–3 en 5: is de behandeling openbaar? Alleen als de wet dat voorschrijft en er geen geldig bevel tot sluiting is.
Een bevel vergt een grond en het vooraf horen van openbaar ministerie, verdachte en andere deelnemers. Tot een besloten
behandeling kan de voorzitter bijzondere toegang verlenen. -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 3, artikel "22" 5]
def art22_openbaar (openbaarVoorgeschreven : Bool) (bevel : Option GeslotenDeuren) (betrokkenenGehoord : Bool) : Bool :=
  openbaarVoorgeschreven && !(bevel.isSome && betrokkenenGehoord)

/-- Art. 22 lid 4: bij twijfel over de identiteit kan de raadkamer die vaststellen. Van de verdachte met vingerafdrukken (art. 27a
lid 2), van de getuige alleen met vragen en een identiteitsbewijs. -/
@[artikel "22" 4]
def art22_lid4_vingerafdrukken (twijfel verdachte : Bool) : Bool := twijfel && verdachte

/-- Art. 23 lid 2–6: wat een procesdeelnemer in raadkamer toekomt. -/
@[artikel "23"]
inductive Raadkamerrecht where
  /-- Lid 2 -/ | gehoordOfOpgeroepen
  /-- Lid 3 -/ | raadsmanOfAdvocaat
  /-- Lid 4 -/ | tolk
  /-- Lid 5 -/ | kennisnemenStukken
  deriving DecidableEq, Repr

/-- Art. 23 lid 2–6: heeft de verdachte dit recht? Het hele pakket vervalt voor zover het onderzoek er ernstig door wordt
geschaad (lid 6). -/
@[artikel "23" 2, artikel "23" 3, artikel "23" 4, artikel "23" 5, artikel "23" 6]
def Raadkamerrecht.geldt (r : Raadkamerrecht) (ernstigGeschaad beheerstNederlandsOnvoldoende : Bool) : Bool :=
  !ernstigGeschaad && (r != .tolk || beheerstNederlandsOnvoldoende)

/-- **Lid 6 raakt ook de bijstand van een raadsman en een tolk**, niet alleen het horen en de stukken. -/
theorem art23_lid6_ookRaadsman (n : Bool) : Raadkamerrecht.raadsmanOfAdvocaat.geldt true n = false := rfl

/-- Art. 23 lid 1: de raadkamer kan bevelen geven zodat het onderzoek volgens het wetboek verloopt. -/
@[artikel "23" 1]
def art23_lid1_bevel (nodigVoorOnderzoek volgensWetboek : Bool) : Bool := nodigVoorOnderzoek && volgensWetboek

/-- Een beschikking van de raadkamer (art. 24). -/
@[artikel "24"]
structure Raadkamerbeschikking where
  gemotiveerd : Bool
  namenLeden : Bool
  dagtekening : Bool
  /-- Lid 2 en 3: getekend door de voorzitter, of bij ontstentenis een ander lid. -/
  getekendVoorzitterOfLid : Bool
  getekendGriffier : Bool
  /-- Lid 3: de griffier kan niet tekenen, en dat staat in de beschikking. -/
  verhinderingGriffierVermeld : Bool := false
  openbareBehandelingVoorgeschreven : Bool := false
  inOpenbaarUitgesproken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 24 lid 1–3: voldoet de beschikking aan de vormvoorschriften? -/
@[artikel "24" 1, artikel "24" 2, artikel "24" 3]
def Raadkamerbeschikking.inOrde (b : Raadkamerbeschikking) : Bool :=
  b.gemotiveerd && b.namenLeden && b.dagtekening && b.getekendVoorzitterOfLid &&
    (b.getekendGriffier || b.verhinderingGriffierVermeld) && (!b.openbareBehandelingVoorgeschreven || b.inOpenbaarUitgesproken)

/-- Art. 24 lid 4 en 5: moet de beschikking nu worden toegezonden? Is om het onderzoek niemand opgeroepen, dan pas zodra het
onderzoek het toelaat. -/
@[artikel "24" 4, artikel "24" 5]
def art24_nuToezenden (nietOpgeroepenWegensOnderzoek onderzoekLaatToe : Bool) : Bool :=
  !nietOpgeroepenWegensOnderzoek || onderzoekLaatToe

/-- Het proces-verbaal van de raadkamer (art. 25). -/
@[artikel "25"]
structure ProcesverbaalRaadkamer where
  zakelijkeInhoudVerklaringen : Bool
  verderVoorgevallen : Bool
  /-- Lid 3: vastgesteld en getekend door voorzitter of ander lid. -/
  getekendRechter : Bool
  getekendGriffier : Bool
  verhinderingGriffierVermeld : Bool := false
  /-- Lid 4: met de beschikking en ingebrachte stukken bij de processtukken gevoegd. -/
  gevoegd : Bool
  deriving DecidableEq, Repr

/-- Art. 25 lid 1, 3 en 4: is het proces-verbaal in orde? -/
@[artikel "25" 1, artikel "25" 3, artikel "25" 4]
def ProcesverbaalRaadkamer.inOrde (p : ProcesverbaalRaadkamer) : Bool :=
  p.zakelijkeInhoudVerklaringen && p.verderVoorgevallen && p.getekendRechter &&
    (p.getekendGriffier || p.verhinderingGriffierVermeld) && p.gevoegd

/-- Art. 25 lid 2: op verlangen komt een opgave in eigen woorden in het proces-verbaal, binnen redelijke grenzen en zo veel
mogelijk. -/
@[artikel "25" 2]
def art25_lid2_eigenWoorden (verlangd redelijkeGrenzen : Bool) : Bool := verlangd && redelijkeGrenzen

end Wetgeving.WetboekVanStrafvordering
