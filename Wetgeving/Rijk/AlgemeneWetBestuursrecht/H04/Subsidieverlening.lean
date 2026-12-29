import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdeling 4.2.3 en 4.2.4 (art. 4:29–4:41): subsidieverlening en verplichtingen van de ontvanger

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De verlening gaat aan de vaststelling vooraf en bindt het bestuursorgaan al; zie `Subsidievaststelling.lean` voor het
vervolg.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-! ## Afdeling 4.2.3: de subsidieverlening -/

/-- Art. 4:29: een beschikking tot verlening kan worden gegeven als de aanvraag is ingediend voor de afloop van de
activiteit of het tijdvak. `andersBepaald`: een wettelijk voorschrift sluit de verlening uit. -/
@[artikel "4:29"]
def art4_29_verleningMogelijk (andersBepaald : Bool) (aanvraag afloop : Dag) : Bool :=
  !andersBepaald && decide (aanvraag < afloop)

/-- Hoe de beschikking het bedrag noemt (art. 4:31 lid 1). -/
@[artikel "4:31" 1]
inductive Art4_31_Bedrag where
  | bedrag (euro : Nat)
  /-- Alleen de wijze van berekening, met een maximum als dat is vermeld (lid 2). -/
  | berekeningswijze (maximum : Option Nat)
  | nietVermeld
  deriving DecidableEq, Repr

/-- Art. 4:31: het bedrag staat erin, of de berekeningswijze met een maximum. Het maximum mag alleen ontbreken als een
wettelijk voorschrift dat toelaat. -/
@[artikel "4:31" 1, artikel "4:31" 2]
def Art4_31_Bedrag.inOrde (maximumNietNodig : Bool) : Art4_31_Bedrag → Bool
  | .bedrag _ => true
  | .berekeningswijze maximum => maximum.isSome || maximumNietNodig
  | .nietVermeld => false

/-- Een beschikking tot subsidieverlening. -/
@[artikel "4:30", artikel "4:31", artikel "4:32"]
structure Subsidieverlening where
  bekendgemaakt : Dag
  /-- Art. 4:30 lid 1. -/
  activiteitenOmschreven : Bool
  /-- Art. 4:30 lid 2: vermeldt dat de omschrijving later kan worden uitgewerkt. -/
  uitwerkingOmschrijvingVermeld : Bool := false
  bedrag : Art4_31_Bedrag
  /-- Art. 4:32: een periodieke aanspraak. -/
  periodiek : Bool := false
  /-- Art. 4:32: het vermelde tijdvak. -/
  tijdvak : Option (Dag × Dag) := none
  /-- Art. 4:40: vermeldt dat de verplichtingen later kunnen worden uitgewerkt. -/
  uitwerkingVerplichtingenVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:30–4:32: de beschikking bevat wat zij moet bevatten. -/
@[artikel "4:30" 1, artikel "4:31", artikel "4:32"]
def Subsidieverlening.volledig (maximumNietNodig : Bool) (v : Subsidieverlening) : Bool :=
  v.activiteitenOmschreven && v.bedrag.inOrde maximumNietNodig && (!v.periodiek || v.tijdvak.isSome)

/-- Wat het bestuursorgaan na de verlening nog kan uitwerken. -/
@[artikel "4:30" 2, artikel "4:40"]
inductive Art4_30_40_Uitwerking where
  | omschrijving | verplichtingen
  deriving DecidableEq, Repr

/-- Art. 4:30 lid 2 en 4:40: later uitwerken kan alleen als de beschikking dat vermeldt. -/
@[artikel "4:30" 2, artikel "4:40"]
def Subsidieverlening.magUitwerken (v : Subsidieverlening) : Art4_30_40_Uitwerking → Bool
  | .omschrijving => v.uitwerkingOmschrijvingVermeld
  | .verplichtingen => v.uitwerkingVerplichtingenVermeld

/-- Van wie de vervulling van een voorwaarde afhangt (art. 4:33). -/
@[artikel "4:33"]
inductive Art4_33_Voorwaarde where
  | handelingBestuursorgaan
  | handelingOntvanger
  /-- Onder a: de ontvanger werkt mee aan een uitvoeringsovereenkomst (art. 4:36). -/
  | medewerkingOvereenkomst
  /-- Onder b: de ontvanger toont aan dat een gebeurtenis heeft plaatsgevonden die geen handeling van een van beiden is.
  -/
  | aantonenGebeurtenis
  /-- Hangt niet uitsluitend van een van beiden af. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 4:33: onder deze voorwaarde mag worden verleend. -/
@[artikel "4:33"]
def art4_33_toegestaan : Art4_33_Voorwaarde → Bool
  | .handelingBestuursorgaan | .handelingOntvanger => false
  | .medewerkingOvereenkomst | .aantonenGebeurtenis | .overig => true

/-- Het begrotingsvoorbehoud van art. 4:34. -/
@[artikel "4:34"]
structure Begrotingsvoorbehoud where
  /-- Lid 1: de begroting was bij de verlening nog niet vastgesteld of goedgekeurd. -/
  begrotingNogNietVast : Bool
  /-- Lid 2: het wettelijk voorschrift waarop de subsidie berust, laat de voorwaarde niet toe. -/
  voorschriftVerzetZich : Bool := false
  /-- Lid 3: de dag van vaststelling of goedkeuring van de begroting. -/
  begrotingVast : Option Dag := none
  /-- Lid 4: dezelfde activiteit werd ook in het vorige begrotingsjaar door dit orgaan gesubsidieerd. -/
  ookVorigJaar : Bool
  deriving DecidableEq, Repr

/-- Art. 4:34 lid 1 en 2: het voorbehoud kan worden gemaakt. -/
@[artikel "4:34" 1, artikel "4:34" 2]
def Begrotingsvoorbehoud.toegestaan (b : Begrotingsvoorbehoud) : Bool :=
  b.begrotingNogNietVast && !b.voorschriftVerzetZich

/-- Art. 4:34 lid 3: de laatste dag om een beroep op het voorbehoud te doen, met verlenging volgens de Algemene
termijnenwet. `none` zolang de begroting niet vaststaat. -/
@[artikel "4:34" 3]
def Begrotingsvoorbehoud.laatsteDag (b : Begrotingsvoorbehoud) : Option Dag :=
  b.begrotingVast.bind fun d => AlgemeneTermijnenwet.einddag d (.weken 4)

/-- Op welke bepaling het beroep op het voorbehoud steunt. -/
@[artikel "4:34" 4, artikel "4:34" 5]
inductive Art4_34_Intrekking where
  /-- Lid 4: intrekking wegens veranderde omstandigheden, met een redelijke termijn en vergoeding van schade
  (art. 4:50). -/
  | art4_50
  /-- Lid 5: intrekking met terugwerkende kracht (art. 4:48 lid 1 onder e). -/
  | art4_48
  deriving DecidableEq, Repr

/-- Art. 4:34 lid 3–5: een beroep op het voorbehoud op dag `nu`, en de weg waarlangs. -/
@[artikel "4:34" 3, artikel "4:34" 4, artikel "4:34" 5]
def Begrotingsvoorbehoud.beroep (b : Begrotingsvoorbehoud) (nu : Dag) : Option Art4_34_Intrekking :=
  if b.toegestaan && b.laatsteDag.all (nu ≤ ·) then some (if b.ookVorigJaar then .art4_50 else .art4_48) else none

/-- De begroting van 1 maart 2024: het voorbehoud vervalt na vrijdag 29 maart. Dat is Goede Vrijdag, dus de termijn
loopt door tot dinsdag 2 april. -/
example : (Begrotingsvoorbehoud.laatsteDag
      { begrotingNogNietVast := true, begrotingVast := some (Datum.nr ⟨2024, 3, 1⟩), ookVorigJaar := false }).map
      Kalender.datumVan = some ⟨2024, 4, 2⟩ := by
  set_option maxRecDepth 8000 in decide

/-- Gronden om verlening te weigeren (art. 4:35). De beschrijvingen vragen een oordeel van het bestuursorgaan. -/
@[artikel "4:35"]
structure Art4_35_Gronden where
  /-- Lid 1 onder a: de activiteiten zullen niet of niet geheel plaatsvinden. -/
  activiteitenBlijvenUit : Bool := false
  /-- Lid 1 onder b: de aanvrager zal niet aan de verplichtingen voldoen. -/
  verplichtingenGeschonden : Bool := false
  /-- Lid 1 onder c: hij zal niet behoorlijk rekening en verantwoording afleggen. -/
  geenVerantwoording : Bool := false
  /-- Lid 2 onder a: onjuiste of onvolledige gegevens, die tot een onjuiste beschikking zouden hebben geleid. -/
  onjuisteGegevens : Bool := false
  /-- Lid 2 onder b: faillissement, surseance of schuldsanering, of een verzoek daartoe. -/
  insolventie : Bool := false
  /-- Lid 3: niet verenigbaar met art. 107 en 108 van het Werkingsverdrag van de EU (staatssteun). -/
  staatssteun : Bool := false
  deriving DecidableEq, Repr

/-- Wat het bestuursorgaan met de aanvraag kan of moet doen. -/
@[artikel "4:35"]
inductive Art4_35_Gevolg where
  | moetWeigeren
  | magWeigeren
  /-- Art. 4:35 geeft geen grond. "In ieder geval" laat andere gronden open. -/
  | geenGrond
  deriving DecidableEq, Repr

/-- Art. 4:35 lid 1 en 2: een van de gronden waarop weigeren mag. -/
@[artikel "4:35" 1, artikel "4:35" 2]
def Art4_35_Gronden.facultatief (g : Art4_35_Gronden) : Bool :=
  g.activiteitenBlijvenUit || g.verplichtingenGeschonden || g.geenVerantwoording || g.onjuisteGegevens || g.insolventie

/-- Art. 4:35: ongeoorloofde staatssteun wordt geweigerd; bij de andere gronden is er een keuze. -/
@[artikel "4:35" 1, artikel "4:35" 2, artikel "4:35" 3]
def art4_35_weigering (g : Art4_35_Gronden) : Art4_35_Gevolg :=
  if g.staatssteun then .moetWeigeren else if g.facultatief then .magWeigeren else .geenGrond

/-- Art. 4:36 lid 2: kan de uitvoeringsovereenkomst de ontvanger verplichten de activiteiten te verrichten? Zonder die
bepaling is de ontvanger daar niet toe verplicht; hij loopt alleen de subsidie mis. -/
@[artikel "4:36" 1, artikel "4:36" 2]
def art4_36_nakomingBedingbaar (overeenkomst andersBepaald aardVerzetZich : Bool) : Bool :=
  overeenkomst && !andersBepaald && !aardVerzetZich

/-! ## Afdeling 4.2.4: verplichtingen van de subsidieontvanger -/

/-- De standaardverplichtingen van art. 4:37 lid 1. -/
@[artikel "4:37" 1]
inductive Art4_37_Verplichting where
  /-- a -/
  | aardEnOmvangActiviteiten
  /-- b -/
  | administratie
  /-- c: gegevens en bescheiden vóór de vaststelling. -/
  | gegevensVerstrekken
  /-- d -/
  | verzekeren
  /-- e: zekerheid voor voorschotten. -/
  | zekerheidStellen
  /-- f -/
  | verantwoording
  /-- g: nadelige gevolgen voor derden beperken. -/
  | gevolgenVoorDerden
  /-- h: controle door een accountant (art. 2:393 lid 1 BW). -/
  | accountantscontrole
  deriving DecidableEq, Repr

/-- Art. 4:37 lid 1: door wie de verplichting kan worden uitgevoerd. Alleen onderdeel h stelt een eis: "een accountant als bedoeld in artikel 393, eerste lid, van
Boek 2 van het Burgerlijk Wetboek". -/
@[artikel "4:37" 1]
def Art4_37_Verplichting.uitvoerbaarDoor (v : Art4_37_Verplichting) (wie : BurgerlijkWetboek.Controleur) : Bool := v != .accountantscontrole || wie.bevoegd

/-- **De administratie mag een boekhouder doen, de controle niet.** -/
theorem art4_37_boekhouder (v : Art4_37_Verplichting) : v.uitvoerbaarDoor .ander = false ↔ v = .accountantscontrole := by cases v <;> decide

/-- Art. 4:37 lid 2: bij de plicht om gegevens te verstrekken gelden art. 4:3 en 4:4 (weigeren van gegevens, en
formulieren) overeenkomstig. -/
@[artikel "4:37" 2]
def art4_37_lid2_art4_3En4_4 (v : Art4_37_Verplichting) : Bool := v == .gegevensVerstrekken

/-- De soorten verplichting van art. 4:37–4:39. -/
@[artikel "4:37", artikel "4:38", artikel "4:39"]
inductive Subsidieverplichting where
  /-- Art. 4:37. -/
  | standaard (v : Art4_37_Verplichting)
  /-- Art. 4:38: een andere verplichting die strekt tot verwezenlijking van het doel van de subsidie. -/
  | doelgebonden
  /-- Art. 4:39: een verplichting die daar niet toe strekt. `wijzeOfMiddelen`: zij gaat over de wijze waarop of de
  middelen waarmee de activiteit wordt verricht. -/
  | nietDoelgebonden (wijzeOfMiddelen : Bool)
  deriving DecidableEq, Repr

/-- Waar een verplichting is opgelegd. -/
inductive OpleggingVerplichting where
  | bijVoorschrift
  /-- Bij de verlening, krachtens een wettelijk voorschrift. -/
  | bijVerleningKrachtensVoorschrift
  /-- Bij de verlening, zonder zo'n voorschrift. -/
  | bijVerlening
  /-- Pas na de verlening, zonder dat dat was aangekondigd. -/
  | later
  deriving DecidableEq, Repr

/-- Art. 4:37–4:39: de verplichting kan zo worden opgelegd. `opVoorschrift`: de subsidie berust op een wettelijk
voorschrift. Een niet-doelgebonden verplichting "voor zover dit bij wettelijk voorschrift is bepaald" is hier toegestaan
bij het voorschrift zelf of krachtens dat voorschrift bij de verlening. -/
@[artikel "4:37" 1, artikel "4:38", artikel "4:39"]
def Subsidieverplichting.toegestaan (opVoorschrift : Bool) (o : OpleggingVerplichting) : Subsidieverplichting → Bool
  | .standaard _ => o != .later
  | .doelgebonden =>
    if opVoorschrift then o == .bijVoorschrift || o == .bijVerleningKrachtensVoorschrift else o == .bijVerlening
  | .nietDoelgebonden wijzeOfMiddelen =>
    wijzeOfMiddelen && (o == .bijVoorschrift || o == .bijVerleningKrachtensVoorschrift)

/-- Een verplichting die niets met het doel van de subsidie te maken heeft, kan nooit alleen bij de verlening worden
bedacht. -/
theorem art4_39_nietBijVerlening (op w : Bool) :
    Subsidieverplichting.toegestaan op .bijVerlening (.nietDoelgebonden w) = false := by
  cases op <;> cases w <;> rfl

/-- Gebeurtenissen die een vergoeding voor vermogensvorming kunnen geven (art. 4:41 lid 2). -/
@[artikel "4:41" 2]
inductive Art4_41_Gebeurtenis where
  /-- a: goederen vervreemd, bezwaard of van bestemming gewijzigd. -/
  | goederenVervreemdOfGewijzigd
  /-- b: schadevergoeding voor verlies of beschadiging. -/
  | schadevergoedingOntvangen
  /-- c -/
  | activiteitenBeeindigd
  /-- d: verlening of vaststelling ingetrokken, of subsidie beëindigd. -/
  | subsidieIngetrokkenOfBeeindigd
  /-- e -/
  | rechtspersoonOntbonden
  deriving DecidableEq, Repr

/-- Art. 4:41 lid 1 en 2: er is een vergoeding verschuldigd. `bepaald` en `hoogteAangegeven`: bij wettelijk voorschrift,
of zonder zo'n voorschrift bij de verlening. -/
@[artikel "4:41" 1, artikel "4:41" 2]
def art4_41_verschuldigd (vermogensvorming bepaald hoogteAangegeven : Bool) (g : Option Art4_41_Gebeurtenis) : Bool :=
  vermogensvorming && bepaald && hoogteAangegeven && g.isSome

/-- Art. 4:41 lid 3: de vergoeding is op tijd vastgesteld: binnen een jaar nadat het bestuursorgaan ervan wist of kon
weten, en in elk geval binnen vijf jaar na de bekendmaking van de laatste vaststelling. -/
@[artikel "4:41" 3]
def art4_41_lid3_tijdig (bekend laatsteVaststelling besluit : Dag) : Bool :=
  decide (besluit ≤ jarenLater bekend 1) && decide (besluit ≤ jarenLater laatsteVaststelling 5)

end Wetgeving.Awb
