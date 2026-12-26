import Wetgeving.Rijk.WetboekVanStrafvordering.Boek5.Rechtshulp

/-!
# Wetboek van Strafvordering, Boek 5, titel 3: overdracht en overname van strafvervolging (art. 5.3.1–5.3.22)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Overdracht aan het buitenland (art. 5.3.1–5.3.5) -/

/-- Een voorstel om de vervolging over te dragen (art. 5.3.1). -/
@[artikel "5.3.1" 1, artikel "5.3.1" 2, artikel "5.3.1" 4, artikel "5.3.1" 6, artikel "5.3.1" 7]
structure Overdrachtsvoorstel where
  goedeRechtsbedeling : Bool
  gemotiveerd : Bool
  /-- Lid 4: een benadeelde partij wil zich voegen. -/
  benadeeldeWilVoegen : Bool := false
  instemmingBenadeelde : Bool := false
  machtigingRechter : Bool := false
  /-- Lid 2: de verdachte zat in voorlopige hechtenis en is vindbaar. -/
  voorlopigeHechtenisToegepast : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.3.1 lid 1 en 4: kan het voorstel worden gedaan? Een benadeelde partij die zich wil voegen, moet instemmen, of de rechter machtigt. -/
@[artikel "5.3.1" 1, artikel "5.3.1" 4]
def Overdrachtsvoorstel.mogelijk (v : Overdrachtsvoorstel) : Bool :=
  v.goedeRechtsbedeling && v.gemotiveerd && (!v.benadeeldeWilVoegen || v.instemmingBenadeelde || v.machtigingRechter)

/-- Art. 5.3.1 lid 2, 3 en 5: alleen na voorlopige hechtenis krijgt de verdachte bericht, en met dat bericht het recht op beklag. -/
@[artikel "5.3.1" 2, artikel "5.3.1" 3, artikel "5.3.1" 5]
def Overdrachtsvoorstel.verdachteBericht (v : Overdrachtsvoorstel) : Bool := v.voorlopigeHechtenisToegepast

/-- Art. 5.3.1 lid 5: beklag bij het gerechtshof binnen veertien dagen. -/
@[artikel "5.3.1" 5]
def art5_3_1_beklagTot (kennisgeving : Dag) : Dag := uitersteDag kennisgeving 14

/-- **Een verdachte die nooit vastzat, hoort niets van de overdracht van zijn zaak** en kan er dus ook niet over klagen. De benadeelde partij heeft wel
altijd een stem. -/
theorem art5_3_1_ongeweten : ({ goedeRechtsbedeling := true, gemotiveerd := true } : Overdrachtsvoorstel).mogelijk = true ∧
    ({ goedeRechtsbedeling := true, gemotiveerd := true } : Overdrachtsvoorstel).verdachteBericht = false := by decide

/-- De stand van het voorstel (art. 5.3.2–5.3.4). -/
@[artikel "5.3.2" 1, artikel "5.3.2" 2, artikel "5.3.2" 3, artikel "5.3.3" 1, artikel "5.3.4"]
inductive Overdrachtsstand where
  | geenVoorstel
  | voorgesteld
  /-- Lid 1 onder a: de minister wees het voorstel af. -/
  | afgewezen
  | verzochtAanStaat
  /-- Onder b; verplicht als het hof na beklag voortzetting beveelt (art. 5.3.2 lid 3). -/
  | verzoekIngetrokken
  /-- Onder c: de andere staat weigerde of staakte de vervolging. -/
  | geweigerdOfGestaakt
  | overgenomen
  deriving DecidableEq, Repr

/-- Art. 5.3.3: mag de officier de zaak hier aanbrengen of een vonnis uitvoeren? Bij hervatting trekt hij de kennisgeving in (lid 2). -/
@[artikel "5.3.3" 1, artikel "5.3.3" 2]
def Overdrachtsstand.vervolgenInNederland : Overdrachtsstand → Bool
  | .geenVoorstel | .afgewezen | .verzoekIngetrokken | .geweigerdOfGestaakt => true
  | .voorgesteld | .verzochtAanStaat | .overgenomen => false

/-- Art. 5.3.2 lid 3: intrekken kan tot de andere staat zijn beslissing heeft gemeld. -/
@[artikel "5.3.2" 3]
def art5_3_2_intrekbaar (beslissingOntvangen : Bool) : Bool := !beslissingOntvangen

/-- Art. 5.3.5: de officier draagt zelf over als het verdrag rechtstreekse toezending uitdrukkelijk kent. -/
@[artikel "5.3.5"]
def art5_3_5_officierZelf (verdragRechtstreeks goedeRechtsbedeling : Bool) : Bool := verdragRechtstreeks && goedeRechtsbedeling

/-! ## Overname uit het buitenland (art. 5.3.6–5.3.17) -/

/-- Een buitenlands verzoek om hier te vervolgen (art. 5.3.7 en 5.3.10). -/
@[artikel "5.3.7" 1, artikel "5.3.7" 2, artikel "5.3.10" 3]
structure Overnameverzoek where
  /-- a, 1° -/ strafbaarInNederland : Bool := true
  /-- a, 2° -/ politiekFeit : Bool := false
  /-- a, 3° -/ militairDelict : Bool := false
  /-- b -/ verjaard : Bool := false
  /-- c -/ discriminatoir : Bool := false
  /-- d: art. 68 Sr. -/ neBisInIdem : Bool := false
  /-- Een terroristisch feit uit een verdrag van art. 5.3.16 lid 4. -/
  terrorismeverdrag : Bool := false
  opVerdrag : Bool := true
  /-- Zonder verdrag moet Nederland zelf kunnen vervolgen (art. 5.3.10 lid 3). -/
  eigenVervolgingMogelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5.3.7 lid 1 en 5.3.16 lid 4: moet de minister het verzoek aanstonds afwijzen? Bij een terrorismeverdrag telt het politieke karakter niet. -/
@[artikel "5.3.7" 1, artikel "5.3.10" 2, artikel "5.3.16" 4]
def Overnameverzoek.afwijzen (v : Overnameverzoek) : Bool :=
  !v.strafbaarInNederland || (v.politiekFeit && !v.terrorismeverdrag) || v.militairDelict || v.verjaard || v.discriminatoir || v.neBisInIdem

/-- Art. 5.3.10: kan het verzoek na advies worden ingewilligd? -/
@[artikel "5.3.10" 1, artikel "5.3.10" 2, artikel "5.3.10" 3, artikel "5.3.10" 4]
def Overnameverzoek.inwilligbaar (v : Overnameverzoek) : Bool := !v.afwijzen && (v.opVerdrag || v.eigenVervolgingMogelijk)

/-- Art. 5.3.7 lid 2 en 3: bij een vreemdeling die niet hier woont kan de minister afwijzen, behalve als het alleen om ontneming gaat of als het verzoek voortkomt
uit een geweigerde uitlevering wegens terrorisme (art. 5.3.16 lid 3; de verwijzing is op 1 juli 2025 hersteld). -/
@[artikel "5.3.7" 2, artikel "5.3.7" 3, artikel "5.3.16" 3]
def art5_3_7_magAfwijzenWoonplaats (vreemdelingBuitenNederland alleenOntneming : Bool) (naGeweigerdeUitlevering : Bool := false) : Bool :=
  vreemdelingBuitenNederland && !alleenOntneming && !naGeweigerdeUitlevering

/-- Aan welke officier de minister het verzoek zendt (art. 5.3.6 en 5.3.8). -/
@[artikel "5.3.6", artikel "5.3.8" 1, artikel "5.3.8" 2, artikel "5.3.20"]
inductive Overnameofficier where
  | woonplaats
  | landelijkParket
  /-- Waar voorwerpen voor de ontneming liggen. -/
  | plaatsVoorwerpen
  deriving DecidableEq, Repr

@[artikel "5.3.8" 1, artikel "5.3.8" 2, artikel "5.3.20"]
def art5_3_8_officier (woontInNederland alleenOntneming vanInternationaalGerecht : Bool) : Overnameofficier :=
  if vanInternationaalGerecht then .landelijkParket
  else if woontInNederland then .woonplaats
  else if alleenOntneming then .plaatsVoorwerpen else .landelijkParket

/-- Art. 5.3.9 en 5.3.11: de betrokkene wordt gehoord als de bevoegdheid uit het verdrag volgt; de minister kan inlichtingen vragen. -/
@[artikel "5.3.9" 1, artikel "5.3.9" 2, artikel "5.3.11"]
def art5_3_9_horen (opVerdrag bevoegdheidUitVerdrag : Bool) : Bool := opVerdrag && bevoegdheidUitVerdrag

/-- Art. 5.3.12 en 5.3.13: intrekken kan tot de zitting begint, of als de opgelegde straf niet kan worden uitgevoerd; de andere staat hoort de uitkomst. -/
@[artikel "5.3.12" 1, artikel "5.3.12" 2, artikel "5.3.13" 1, artikel "5.3.13" 2]
def art5_3_12_intrekbaar (zittingBegonnen nieuweOmstandigheden strafNietUitvoerbaar : Bool) : Bool :=
  (!zittingBegonnen && nieuweOmstandigheden) || strafNietUitvoerbaar

/-- Art. 5.3.14: **iemand die Nederland niet mag vervolgen, kan toch worden aangehouden en vastgezet** als een verdrag dat toelaat; art. 52–88 en de
schadevergoeding van art. 533 gelden dan. -/
@[artikel "5.3.14"]
def art5_3_14_aanhouden (bevoegdTotVervolging verdragLaatToe : Bool) : Bool := bevoegdTotVervolging || verdragLaatToe

/-- Art. 5.3.15 lid 2: bij overname van alleen de ontneming kan een strafrechtelijk financieel onderzoek worden ingesteld. -/
@[artikel "5.3.15" 2]
def art5_3_15_financieelOnderzoek (overnameOntneming : Bool) : Bool := overnameOntneming

/-- Art. 5.3.16 lid 1–3: een geweigerde uitlevering voor een feit uit een terrorismeverdrag geldt als een ingewilligd verzoek tot vervolging. -/
@[artikel "5.3.16" 1, artikel "5.3.16" 2, artikel "5.3.16" 3]
def art5_3_16_geldtAlsOvername (terrorismeverdrag staatGebonden uitleveringGeweigerd : Bool) : Bool :=
  terrorismeverdrag && staatGebonden && uitleveringGeweigerd

/-- **Een terreurverdachte die niet wordt uitgeleverd, wordt hier vervolgd, ook als hij hier niet woont.** -/
theorem art5_3_16_woonplaatsTeltNiet (t s u : Bool) (h : art5_3_16_geldtAlsOvername t s u = true) (v o : Bool) :
    art5_3_7_magAfwijzenWoonplaats v o (art5_3_16_geldtAlsOvername t s u) = false := by simp [art5_3_7_magAfwijzenWoonplaats, h]

/-- **Uitleveren of vervolgen**: voor een terroristisch feit uit een verdrag beschermt een geweigerde uitlevering niet tegen vervolging hier, en het
politieke karakter van de daad helpt niet. -/
theorem art5_3_16_uitleverenOfVervolgen : art5_3_16_geldtAlsOvername true true true = true ∧
    ({ politiekFeit := true, terrorismeverdrag := true } : Overnameverzoek).afwijzen = false := by decide

/-- Art. 5.3.17: bij rechtstreekse toezending volgens een verdrag beslist de officier zelf. -/
@[artikel "5.3.17" 1, artikel "5.3.17" 2]
def art5_3_17_officierBeslist (verdragRechtstreeks : Bool) : Bool := verdragRechtstreeks

/-- Art. 5.3.18–5.3.22: een verzoek van een internationaal gerecht gaat altijd langs de minister. De afwijzingsgronden van art. 5.3.7 zijn daar niet van
overeenkomstige toepassing verklaard; alleen art. 5.3.12 en 5.3.15 lid 1. -/
@[artikel "5.3.18" 1, artikel "5.3.18" 2, artikel "5.3.19", artikel "5.3.21" 1, artikel "5.3.21" 2, artikel "5.3.21" 3, artikel "5.3.22"]
def art5_3_21_moetAfwijzen (vanInternationaalGerecht : Bool) (v : Overnameverzoek) : Bool := !vanInternationaalGerecht && v.afwijzen

/-- **Het verbod om tweemaal te vervolgen staat niet in de regels voor een internationaal gerecht**; de minister mag dan afwijzen, maar hoeft het volgens
deze titel niet. Art. 68 Sr zelf blijft gelden. -/
theorem art5_3_22_zonderGronden (v : Overnameverzoek) : art5_3_21_moetAfwijzen true v = false := rfl

end Wetgeving.WetboekVanStrafvordering
