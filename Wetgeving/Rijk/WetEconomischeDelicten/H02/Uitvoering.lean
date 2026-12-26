import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Geldsancties

/-!
# Wet op de economische delicten, titel II: regeling, bewind, overlijden en tenuitvoerlegging

Bron: BWBR0002063, toestand van 10 november 2026. Art. 10, 11, 13, 14 en 16.
-/

namespace Wetgeving.WetEconomischeDelicten

/-! ## Art. 10: de regeling van de gevolgen -/

/-- Art. 10 lid 1, tweede zin: wat de rechter bij een stillegging nog kan bevelen. -/
@[artikel "10" 1]
inductive Art10_Bevel where
  | bescheidenInleveren
  | voorradenVerkopenOnderToezicht
  | medewerkenAanInventarisatie
  deriving DecidableEq, Repr

/-- Art. 10 lid 1: deze bevelen kunnen alleen naast een stillegging (art. 7 onder c). -/
@[artikel "10" 1]
def art10_lid1_bevelMogelijk (straffen : List Art7_BijkomendeStraf) (_ : Art10_Bevel) : Bool :=
  straffen.contains .stillegging

/-- Art. 10 lid 1: bij onderbewindstelling benoemt de rechter een of meer bewindvoerders. -/
@[artikel "10" 1]
def art10_lid1_bewindvoerdersInOrde (m : Art8_Maatregel) (aantalBewindvoerders : Nat) : Bool :=
  m != .onderbewindstelling || decide (1 ≤ aantalBewindvoerders)

/-- Art. 10 lid 2: wie een latere regeling of wijziging uitlokt. -/
@[artikel "10" 2]
inductive Art10_Initiatief where
  | vorderingOM | verzoekVeroordeelde | ambtshalve
  deriving DecidableEq, Repr

/-- Art. 10 lid 2: de rechter die de straf of maatregel oplegde kan later alsnog een regeling geven, maar
niet uit eigen beweging. -/
@[artikel "10" 2]
def art10_lid2_laterRegelen (zelfdeRechter : Bool) (i : Art10_Initiatief) : Bool :=
  zelfdeRechter && i != .ambtshalve

/-- Art. 10 lid 2 laat de regels voor ontneming onverlet: de inningsregels die art. 6:4:9 Wetboek van Strafvordering noemt blijven gelden. -/
@[artikel "10" 2]
def art10_lid2_inningGeldt (artikel : String) (lid : Nat) : Bool := WetboekVanStrafvordering.art6_4_9_vanToepassing artikel lid

/-- Art. 10 lid 2 laat ook art. 6:6:26 Wetboek van Strafvordering onverlet: vermindering of kwijtschelding van het ontnemingsbedrag kan tot drie
jaar na de laatste betaling. -/
@[artikel "10" 2]
def art10_lid2_kwijtscheldingMogelijk (laatsteBetaling : Option Dag) (nu : Dag) : Bool :=
  WetboekVanStrafvordering.art6_6_26_verzoekMogelijk laatsteBetaling nu

/-- Hoe een zaak wordt behandeld en beslist. -/
structure Rechtsgang where
  behandelingOpenbaar : Bool
  uitspraakOpenbaar : Bool
  motiveringVerplicht : Bool
  rechtsmiddelOpen : Bool
  deriving DecidableEq, Repr

/-- Art. 10 lid 2: gesloten deuren, uitspraak in het openbaar, met redenen omkleed, geen rechtsmiddel. -/
@[artikel "10" 2]
def art10_lid2_rechtsgang : Rechtsgang := ⟨false, true, true, false⟩

/-- Art. 10 lid 3: nadere voorschriften ter uitvoering van dit artikel zijn aan de Kroon. -/
@[artikel "10" 3]
def art10_lid3_nadereVoorschriften (doorKroon terUitvoeringVanArt10 : Bool) : Bool :=
  doorKroon && terUitvoeringVanArt10

/-! ## Art. 11: het bewind -/

/-- Art. 11 lid 1: een ander verricht alleen met machtiging van de bewindvoerder een daad van beheer, tenzij
de rechter anders bepaalt. -/
@[artikel "11" 1]
def art11_lid1_beheerdaadToegestaan (doorBewindvoerder machtiging rechterBepaaltAnders : Bool) : Bool :=
  doorBewindvoerder || machtiging || rechterBepaaltAnders

/-- Art. 11 lid 1: de bewindvoerder heeft de rechten en plichten van de bewindvoerder van een afwezige (art. 1:409 van het Burgerlijk Wetboek),
en die weer een deel van die van een voogd (art. 1:410). Geldt dit artikel van de voogdijregels ook voor hem? -/
@[artikel "11" 1]
def art11_lid1_voogdijregelGeldt (artikelnummer lid : Nat) (rechterBepaaltAnders : Bool) : Bool :=
  !rechterBepaaltAnders && BurgerlijkWetboek.art1_410_vanToepassing artikelnummer lid

/-- **De bewindvoerder van een onderneming heeft voor verkoop, lenen en zelfs voor het voortzetten van de zaak de kantonrechter nodig**, als de
strafrechter niets anders bepaalt: via art. 1:409 en 1:410 gelden art. 1:345 en 1:351 van het Burgerlijk Wetboek. -/
theorem art11_lid1_machtiging :
    art11_lid1_voogdijregelGeldt 345 1 false = true ∧ art11_lid1_voogdijregelGeldt 351 1 false = true ∧
      ([.beschikken false, .lenenOfBorg, .ondernemingVoortzetten] : List BurgerlijkWetboek.Voogdhandeling).all (·.kantonrechterNodig) = true := by decide

/-- Art. 11 lid 2: waar de griffier een onderbewindstelling bekendmaakt. -/
@[artikel "11" 2]
structure Art11_Openbaarmaking where
  staatscourant : Bool
  nieuwsbladen : Nat
  handelsregister : Bool
  deriving DecidableEq, Repr

@[artikel "11" 2]
def Art11_Openbaarmaking.volledig (o : Art11_Openbaarmaking) : Bool :=
  o.staatscourant && decide (1 ≤ o.nieuwsbladen) && o.handelsregister

vereist Handelsregisterwet2007 voor Art11_Openbaarmaking.volledig
  omdat "lid 2: inschrijving van de onderbewindstelling"

/-! ## Art. 13 en 14: overlijden en tenuitvoerlegging -/

/-- Een sanctie waarvan art. 13 zegt wat er na de dood van de veroordeelde mee gebeurt. -/
@[artikel "13"]
inductive Art13_Sanctie where
  | verbeurdverklaring | onderbewindstelling
  deriving DecidableEq, Repr

/-- Art. 13: verbeurdverklaring blijft uitvoerbaar, onderbewindstelling vervalt. -/
@[artikel "13"]
def art13_blijftNaOverlijden : Art13_Sanctie → Bool
  | .verbeurdverklaring => true
  | .onderbewindstelling => false

/-- Art. 14: waartoe de veroordeelde is veroordeeld. -/
@[artikel "14"]
inductive Art14_Kosten where
  | openbaarmakingUitspraak
  | vernietiging
  | andereKosten
  deriving DecidableEq, Repr

/-- Art. 14: op welke manier de kosten worden geïnd. -/
@[artikel "14"]
inductive Art14_Wijze where
  /-- Lid 1: als een geldboete, maar zonder vervangende vrijheidsstraf. -/
  | alsGeldboeteZonderVervangendeVrijheidsstraf
  /-- Lid 2: als de ontnemingsmaatregel van art. 36e Wetboek van Strafrecht. -/
  | alsOntneming
  deriving DecidableEq, Repr

/-- Art. 14: de wijze van tenuitvoerlegging. De kosten van openbaarmaking regelt dit artikel niet. -/
@[artikel "14"]
def art14_wijze : Art14_Kosten → Option Art14_Wijze
  | .openbaarmakingUitspraak => none
  | .vernietiging => some .alsOntneming
  | .andereKosten => some .alsGeldboeteZonderVervangendeVrijheidsstraf

/-- Art. 14: hoeveel dagen vrijheidsbeneming ten hoogste dreigt als de kosten niet worden betaald: niets bij lid 1, en de
gijzeling van art. 36e lid 11 Wetboek van Strafrecht bij lid 2. -/
@[artikel "14"]
def Art14_Wijze.maximumGijzeling (bedrag : Nat) : Art14_Wijze → Nat
  | .alsGeldboeteZonderVervangendeVrijheidsstraf => 0
  | .alsOntneming => WetboekVanStrafrecht.art36e_lid11_gijzeling bedrag

/-- Wie de kosten van vernietiging niet betaalt, kan worden gegijzeld (art. 36e lid 11 Wetboek van Strafrecht). Bij andere kosten dreigt nooit
vrijheidsbeneming. -/
theorem art14_gijzelingAlleenBijVernietiging (bedrag : Nat) :
    (art14_wijze .vernietiging).map (·.maximumGijzeling bedrag) = some (WetboekVanStrafrecht.art36e_lid11_gijzeling bedrag) ∧
      (art14_wijze .andereKosten).map (·.maximumGijzeling bedrag) = some 0 := ⟨rfl, rfl⟩

/-! ## Art. 16: de verdachte is overleden of onbekend -/

/-- Waarom er geen veroordeling kan volgen. -/
@[artikel "16"]
inductive Art16_Verdachte where
  /-- Overleden voordat er een onherroepelijke uitspraak was. -/
  | overleden
  | onbekend
  deriving DecidableEq, Repr

/-- Art. 16 lid 1: wat de rechter dan nog kan. -/
@[artikel "16" 1]
inductive Art16_Beslissing where
  /-- a: verbeurdverklaring van al in beslag genomen voorwerpen. -/
  | verbeurdverklaring
  /-- b: herstel ten laste van de boedel. -/
  | herstelTenLasteVanBoedel
  deriving DecidableEq, Repr

/-- Art. 16 leden 1 en 6: op vordering van het openbaar ministerie, als schuld aannemelijk is. Bij een
onbekende dader alleen verbeurdverklaring: lid 6 noemt onderdeel b niet. -/
@[artikel "16"]
def art16_mogelijk (vorderingOM aannemelijk alInBeslagGenomen : Bool) (p : Art16_Verdachte) :
    Art16_Beslissing → Bool
  | .verbeurdverklaring => vorderingOM && aannemelijk && alInBeslagGenomen
  | .herstelTenLasteVanBoedel => vorderingOM && aannemelijk && p == .overleden

/-- Bij een onbekende dader kan de rechter verbeurd verklaren, maar geen herstel opleggen: er is geen boedel. -/
theorem art16_onbekend (om aannemelijk beslag : Bool) :
    art16_mogelijk om aannemelijk beslag .onbekend .herstelTenLasteVanBoedel = false ∧
      art16_mogelijk true true true .onbekend .verbeurdverklaring = true := by
  constructor <;> simp [art16_mogelijk]

/-- Art. 16 leden 2 en 6: hoe de beschikking bekend wordt gemaakt. Betekening aan het sterfhuis hoort alleen
bij een overledene. -/
@[artikel "16"]
def art16_bekendmakingVolledig (p : Art16_Verdachte) (staatscourant : Bool) (nieuwsbladen : Nat)
    (betekendAanSterfhuis : Bool) : Bool :=
  staatscourant && decide (1 ≤ nieuwsbladen) && (p == .onbekend || betekendAanSterfhuis)

/-- Art. 16 lid 3: een belanghebbende kan binnen drie maanden na de openbaarmaking of betekening bezwaar
maken. Een termijn van drie maanden valt onder de Algemene termijnenwet. Is er op twee dagen bekendgemaakt, dan
is `bekendmaking` de laatste. -/
@[artikel "16" 3]
def art16_lid3_laatsteDag (bekendmaking : Dag) : Dag :=
  AlgemeneTermijnenwet.verschuif (Kalender.maandenLater bekendmaking 3)

/-- Art. 16 leden 4 en 5: de officier wordt gehoord, de belanghebbende gehoord of behoorlijk opgeroepen; de
beslissing is gemotiveerd en er staat geen rechtsmiddel open. -/
@[artikel "16"]
def art16_beslissingInOrde (officierGehoord belanghebbendeGehoord behoorlijkOpgeroepen gemotiveerd : Bool) :
    Bool :=
  officierGehoord && (belanghebbendeGehoord || behoorlijkOpgeroepen) && gemotiveerd

set_option maxRecDepth 8000 in
/-- Bekendgemaakt op 9 november 2023: drie maanden later is vrijdag 9 februari 2024. -/
example : art16_lid3_laatsteDag (Datum.nr ⟨2023, 11, 9⟩) = Datum.nr ⟨2024, 2, 9⟩ := by decide

end Wetgeving.WetEconomischeDelicten
