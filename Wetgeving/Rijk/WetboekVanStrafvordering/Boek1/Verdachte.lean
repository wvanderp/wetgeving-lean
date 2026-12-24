import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel II: de verdachte (art. 27–29f)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Art. 28 lid 1 staat in `Boek1/Raadsman.lean`.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Art. 27–27b: wie verdachte is, en zijn identiteit -/

/-- Art. 27 lid 1 en 2: wie als verdachte geldt. Vóór de vervolging is een redelijk vermoeden van schuld nodig, op feiten of
omstandigheden gebaseerd; daarna is het degene tegen wie de vervolging is gericht, ook als dat vermoeden ontbreekt. -/
@[artikel "27" 1, artikel "27" 2]
def art27_verdachte (vervolgingAangevangen redelijkVermoeden vervolgingTegenHem : Bool) : Bool :=
  if vervolgingAangevangen then vervolgingTegenHem else redelijkVermoeden

/-- Art. 27 lid 3: wie de rechten van de verdachte heeft zonder verdachte te zijn. -/
@[artikel "27" 3]
inductive Verdachterechten where
  | verdachte
  /-- Ambtenaar die geweld gebruikte, met een ingesteld feitenonderzoek (art. 511a). -/
  | ambtenaarInFeitenonderzoek
  /-- Veroordeelde tegen wie een strafrechtelijk financieel onderzoek loopt. -/
  | veroordeeldeFinancieelOnderzoek
  /-- Veroordeelde over wiens ontneming (art. 36e Sr) nog niet onherroepelijk is beslist. -/
  | veroordeeldeOntnemingOpen
  | ander
  deriving DecidableEq, Repr

@[artikel "27" 3]
def Verdachterechten.heeft (v : Verdachterechten) : Bool := v != .ander

/-- Art. 27 lid 4: recht op een tolk, met de uitbreiding van art. 131b. -/
@[artikel "27" 4]
def art27_lid4_tolk (beheerstNederlandsOnvoldoende kanNietHorenOfSpreken : Bool) : Bool :=
  art131b_tolk beheerstNederlandsOnvoldoende kanNietHorenOfSpreken

/-- Wat wordt gedaan om de identiteit vast te stellen (art. 27a). -/
@[artikel "27a"]
inductive Identiteitshandeling where
  /-- Lid 1: vragen naar naam, voornamen, geboorteplaats en -datum, ingeschreven adres en feitelijke verblijfplaats. -/
  | vragen
  /-- Lid 1: onderzoek van een identiteitsbewijs. -/
  | identiteitsbewijs
  /-- Lid 1, derde zin: foto's en vingerafdrukken nemen. -/
  | fotosEnVingerafdrukken
  /-- Lid 2: vingerafdrukken nemen en met de verwerkte vergelijken. -/
  | vingerafdrukkenVergelijken
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 74 Sr.** Art. 27a lid 1: wat bij het vaststellen van de identiteit hoort. `geval55c`: een geval van
art. 55c lid 2 of 3. -/
@[artikel "27a" 1]
def art27a_lid1_vaststellen (geval55c : Bool) : List Identiteitshandeling :=
  [.vragen, .identiteitsbewijs] ++ if geval55c then [.fotosEnVingerafdrukken] else []

/-- Art. 27a lid 2: de verificatie. Zijn er al vingerafdrukken verwerkt, dan worden die vergeleken; anders volstaat een
identiteitsbewijs. -/
@[artikel "27a" 2]
def art27a_lid2_verifieren (vingerafdrukkenVerwerkt : Bool) : List Identiteitshandeling :=
  if vingerafdrukkenVerwerkt then [.vingerafdrukkenVergelijken] else [.identiteitsbewijs]

/-- Is dit document bruikbaar als identiteitsbewijs? Art. 1 Wet op de identificatieplicht. -/
@[artikel "27a" 1]
def art27a_bruikbaar (d : WetOpDeIdentificatieplicht.Document) : Bool := WetOpDeIdentificatieplicht.art1_identiteitsbewijs d

/-- Waarvoor het strafrechtsketennummer wordt gebruikt, of met wie gegevens worden uitgewisseld (art. 27b lid 2 en 3). -/
@[artikel "27b" 2, artikel "27b" 3]
inductive Uitwisseling where
  /-- Tussen functionarissen en organen die het strafrecht toepassen. -/
  | strafrechtsketen
  /-- Met uitvoerders van de Vreemdelingenwet 2000, in een geval dat bij algemene maatregel van bestuur is bepaald. -/
  | vreemdelingenwet (gevalBepaald : Bool)
  /-- Met andere gebruikers van het burgerservicenummer. -/
  | andereGebruiker
  deriving DecidableEq, Repr

/-- Welk nummer bij uitwisseling hoort. -/
inductive Persoonsnummer where
  | strafrechtsketennummer | burgerservicenummer
  deriving DecidableEq, Repr

/-- Art. 27b lid 2 en 3: het voorgeschreven nummer. -/
@[artikel "27b" 2, artikel "27b" 3]
def Uitwisseling.nummer : Uitwisseling → Option Persoonsnummer
  | .strafrechtsketen => some .strafrechtsketennummer
  | .vreemdelingenwet bepaald => if bepaald then some .strafrechtsketennummer else none
  | .andereGebruiker => some .burgerservicenummer

/-- Art. 27b lid 1: de minister kent een nummer toe na vaststelling van de identiteit, als er nog geen is. Wie er al een heeft,
houdt het. -/
@[artikel "27b" 1]
def art27b_lid1_nummer {N : Type} (identiteitVastgesteld : Bool) (bestaand : Option N) (nieuw : N) : Option N :=
  match bestaand with
  | some n => some n
  | none => if identiteitVastgesteld then some nieuw else none

/-- Art. 27b lid 6: binnen vier weken uitsluitsel op een schriftelijk verzoek om inzage; een afwijzing is schriftelijk. De
verwerking zelf, in de strafrechtsketendatabank (lid 4, 5 en 7), volgt de Wet justitiële en strafvorderlijke gegevens. -/
@[artikel "27b" 4, artikel "27b" 5, artikel "27b" 6, artikel "27b" 7]
def art27b_lid6_uitersteDag (verzoek : Dag) : Dag := uitersteDag verzoek (weken 4)

vereist WetJustitieleEnStrafvorderlijkeGegevens voor art27b_lid6_uitersteDag omdat "lid 5: overeenkomstige toepassing op de databank"

/-! ## Art. 27c–27e: mededeling van rechten -/

/-- Een verdachte in contact met de opsporing (art. 27c–28e). -/
structure VerdachteInVerhoor where
  aangehouden : Bool := false
  staandeGehouden : Bool := false
  /-- Hij beheerst de Nederlandse taal niet of onvoldoende (of kan niet horen of spreken, art. 131b). -/
  tolkNodig : Bool := false
  nederlandseNationaliteit : Bool := true
  /-- Open norm van art. 28b lid 1: een kwetsbare verdachte. -/
  kwetsbaar : Bool := false
  feit : Feit
  deriving DecidableEq, Repr

/-- De rechten waarop de verdachte wordt gewezen (art. 27c lid 1–3). -/
@[artikel "27c"]
inductive Rechtsmededeling where
  /-- Lid 1 en 3 onder a: van welk strafbaar feit hij wordt verdacht. -/
  | feit
  /-- Lid 2 en 3 onder b. -/
  | rechtsbijstand
  | vertolkingEnVertaling
  /-- Onder c: art. 29 lid 2. -/
  | zwijgrecht
  /-- Onder d: art. 30–34. -/
  | processtukken
  /-- Onder e. -/
  | termijnVoorgeleiding
  /-- Onder f. -/
  | opheffingOfSchorsing
  /-- Onder g: art. 27e lid 1. -/
  | persoonInKennis
  /-- Onder h: art. 27e lid 2. -/
  | consulairePost
  /-- Onder i. -/
  | bijAMvB
  deriving DecidableEq, Repr

/-- Art. 27c lid 1–3, met art. 29 lid 2: wat vóór het eerste verhoor is meegedeeld. Aan wie is aangehouden schriftelijk en
onverwijld na de aanhouding. -/
@[artikel "27c" 1, artikel "27c" 2, artikel "27c" 3]
def VerdachteInVerhoor.mededelingen (v : VerdachteInVerhoor) : List Rechtsmededeling :=
  if v.aangehouden then
    [.feit, .rechtsbijstand, .vertolkingEnVertaling, .zwijgrecht, .processtukken, .termijnVoorgeleiding, .opheffingOfSchorsing,
      .persoonInKennis, .consulairePost, .bijAMvB]
  else [.feit, .rechtsbijstand, .zwijgrecht] ++ if v.tolkNodig then [.vertolkingEnVertaling] else []

/-- **Wie voor verhoor wordt uitgenodigd, hoort niet dat hij processtukken mag inzien.** Die mededeling krijgt alleen de
aangehouden verdachte. -/
theorem art27c_uitgenodigdeZonderStukken (v : VerdachteInVerhoor) (h : v.aangehouden = false) :
    Rechtsmededeling.processtukken ∉ v.mededelingen := by
  unfold VerdachteInVerhoor.mededelingen
  rw [h]
  cases v.tolkNodig <;> decide

/-- Wanneer de mededeling van het feit op zijn laatst komt (art. 27c lid 1). -/
@[artikel "27c" 1]
inductive Mededelingsmoment where
  | bijStaandehoudingOfAanhouding
  | voorEersteVerhoor
  deriving DecidableEq, Repr

@[artikel "27c" 1]
def VerdachteInVerhoor.momentFeit (v : VerdachteInVerhoor) : Mededelingsmoment :=
  if v.aangehouden || v.staandeGehouden then .bijStaandehoudingOfAanhouding else .voorEersteVerhoor

/-- Art. 27c lid 4 en 5: de mededeling is in orde als zij in een begrijpelijke taal is gedaan en in het proces-verbaal staat. -/
@[artikel "27c" 4, artikel "27c" 5]
def art27c_correct (v : VerdachteInVerhoor) (begrijpelijkeTaal inProcesverbaal : Bool) : Bool :=
  (!v.tolkNodig || begrijpelijkeTaal) && inProcesverbaal

/-- Nieuwe momenten waarop het recht op rechtsbijstand wordt meegedeeld (art. 27ca). -/
@[artikel "27ca" 1, artikel "27ca" 2]
inductive Herinneringsmoment where
  /-- Lid 1 onder a -/ | voorInverzekeringstelling | voorVorderingBewaring
  /-- Lid 1 onder b -/ | eersteVerhoorRechterCommissaris
  /-- Lid 1 onder c -/ | aantekeningRechtsmiddel
  /-- Lid 2 onder a -/ | betekeningDagvaarding
  /-- Lid 2 onder b -/ | oproepingNaVerzet
  /-- Lid 2 onder c -/ | rechtsmiddelOpenbaarMinisterie
  /-- Lid 2 onder d -/ | dagBehandelingCassatie
  deriving DecidableEq, Repr

/-- Art. 27ca lid 2: gebeurt de mededeling schriftelijk, bij de betekening? -/
@[artikel "27ca" 2]
def Herinneringsmoment.schriftelijk : Herinneringsmoment → Bool
  | .betekeningDagvaarding | .oproepingNaVerzet | .rechtsmiddelOpenbaarMinisterie | .dagBehandelingCassatie => true
  | _ => false

/-- Art. 27cb: verhoor van een aangehouden verdachte zo veel mogelijk op een plaats die daarvoor is bestemd of door
(hulp)officier is aangewezen. -/
@[artikel "27cb"]
def art27cb_plaats (bestemdVoorVerhoor aangewezen nietMogelijk : Bool) : Bool := bestemdVoorVerhoor || aangewezen || nietMogelijk

/-- Art. 27d: is de rol van de gehoorde persoon duidelijk gemaakt? Ontstaat tijdens een getuigenverhoor verdenking, dan volgen
eerst de mededelingen van art. 27c lid 1 en 2, tenzij het verhoor stopt. -/
@[artikel "27d" 1, artikel "27d" 2]
def art27d_verhoorMagDoorgaan (rolBijUitnodigingGenoemd verdenkingTijdensVerhoor mededelingenGedaan : Bool) : Bool :=
  rolBijUitnodigingGenoemd && (!verdenkingTijdensVerhoor || mededelingenGedaan)

/-- De dringende noodzaak van art. 27e lid 3 en art. 28e lid 2, in dezelfde woorden. -/
@[artikel "27e" 3, artikel "28e" 2]
inductive DringendeNoodzaak where
  /-- a: ernstige negatieve gevolgen voor leven, vrijheid of fysieke integriteit van een persoon voorkomen. -/
  | levenVrijheidIntegriteit
  /-- b: aanzienlijke schade aan het onderzoek voorkomen. -/
  | schadeOnderzoek
  deriving DecidableEq, Repr

/-- Wie op verzoek bericht krijgt van de vrijheidsbeneming (art. 27e lid 1 en 2). -/
@[artikel "27e" 1, artikel "27e" 2]
inductive InKennisTeStellen where
  | aangeduidePersoon | consulairePost
  deriving DecidableEq, Repr

/-- Art. 27e: moet de hulpofficier nu bericht geven? Uitstel kan alleen bij de aangeduide persoon; de consulaire post staat niet
in lid 3. -/
@[artikel "27e" 1, artikel "27e" 2, artikel "27e" 3, artikel "27e" 4]
def art27e_nuKennisgeven (w : InKennisTeStellen) (v : VerdachteInVerhoor) (verzoek : Bool)
    (uitstel : Option DringendeNoodzaak) : Bool :=
  v.aangehouden && verzoek && match w with
    | .aangeduidePersoon => uitstel.isNone
    | .consulairePost => !v.nederlandseNationaliteit

/-- **De familie kan worden uitgesteld, het consulaat niet.** Ook als er een mensenleven op het spel staat. -/
theorem art27e_consulaatNietUitstelbaar (v : VerdachteInVerhoor) (z : Bool) (u : Option DringendeNoodzaak) :
    art27e_nuKennisgeven .consulairePost v z u = art27e_nuKennisgeven .consulairePost v z none := rfl

/-! ## Art. 28–28e: rechtsbijstand bij het politieverhoor -/

/-- Art. 28 lid 2–5: hoe het recht op een raadsman wordt ingevuld. Meer dan één aangewezen raadsman kan in bijzondere gevallen op
gemotiveerd verzoek (lid 3); de verdachte krijgt zo veel mogelijk gelegenheid tot contact (lid 4); voor een tolk zorgt de
raadsman zelf (lid 5). -/
@[artikel "28" 2, artikel "28" 3, artikel "28" 4, artikel "28" 5]
def art28_lid3_tweedeRaadsman (bijzonderGeval gemotiveerdVerzoek : Bool) : Bool := bijzonderGeval && gemotiveerdVerzoek

/-- Afstand van het recht op rechtsbijstand (art. 28a). -/
@[artikel "28a"]
structure AfstandRechtsbijstand where
  vrijwilligEnOndubbelzinnig : Bool
  /-- Lid 2: ingelicht over de gevolgen en over de mogelijkheid terug te komen. -/
  ingelicht : Bool
  /-- Art. 28c lid 2: die inlichting kwam van een raadsman. -/
  ingelichtDoorRaadsman : Bool := false
  procesverbaal : Bool
  deriving DecidableEq, Repr

/-- Art. 28b lid 1: krijgt hij een raadsman zonder erom te vragen? Kwetsbaar, of op het misdrijf staat twaalf jaar of meer. -/
@[artikel "28b" 1]
def VerdachteInVerhoor.raadsmanAmbtshalve (v : VerdachteInVerhoor) : Bool :=
  v.aangehouden && (v.kwetsbaar || v.feit.jarenOfMeer 12)

/-- Art. 28a en 28c lid 2: is de afstand van het onderhoud vooraf geldig? Bij de verdachte van art. 28b lid 1 moet een raadsman
hem hebben ingelicht. -/
@[artikel "28a" 1, artikel "28a" 2, artikel "28c" 2]
def AfstandRechtsbijstand.geldig (a : AfstandRechtsbijstand) (v : VerdachteInVerhoor) : Bool :=
  a.vrijwilligEnOndubbelzinnig && a.ingelicht && a.procesverbaal && (!v.raadsmanAmbtshalve || a.ingelichtDoorRaadsman)

/-- Hoe de verdachte aan een raadsman komt (art. 28b lid 1–3). -/
@[artikel "28b"]
inductive Raadsmanregeling where
  /-- Lid 1: het bestuur van de raad voor rechtsbijstand wordt onverwijld ingelicht en wijst aan. -/
  | aanwijzingAmbtshalve
  /-- Lid 2: hetzelfde, als hij desgevraagd rechtsbijstand wenst. -/
  | aanwijzingOpVerzoek
  /-- Lid 3: hij mag zelf een gekozen raadsman bellen. -/
  | zelfContact
  /-- Er is een gekozen raadsman of vervanger op tijd beschikbaar. -/
  | gekozenBeschikbaar
  | geen
  deriving DecidableEq, Repr

/-- Art. 28b lid 1–3: welke regeling geldt voor de aangehouden verdachte. -/
@[artikel "28b" 1, artikel "28b" 2, artikel "28b" 3]
def VerdachteInVerhoor.raadsmanregeling (v : VerdachteInVerhoor) (wenstBijstand gekozenTijdigBeschikbaar : Bool) :
    Raadsmanregeling :=
  if v.raadsmanAmbtshalve then if gekozenTijdigBeschikbaar then .gekozenBeschikbaar else .aanwijzingAmbtshalve
  else if !v.aangehouden || !wenstBijstand then .geen
  else if v.feit.voorlopigeHechtenis then if gekozenTijdigBeschikbaar then .gekozenBeschikbaar else .aanwijzingOpVerzoek
  else .zelfContact

/-- **Voor een licht feit wijst niemand een raadsman aan.** Staat op het feit geen voorlopige hechtenis en is de verdachte niet
kwetsbaar, dan moet hij zelf een advocaat vinden. -/
theorem art28b_lichtFeit (v : VerdachteInVerhoor) (w g : Bool) (h : v.feit.voorlopigeHechtenis = false)
    (k : v.raadsmanAmbtshalve = false) :
    v.raadsmanregeling w g ≠ .aanwijzingOpVerzoek ∧ v.raadsmanregeling w g ≠ .aanwijzingAmbtshalve := by
  unfold VerdachteInVerhoor.raadsmanregeling
  rw [h, k]
  constructor <;> cases w <;> cases v.aangehouden <;> simp

/-- Art. 28b lid 4: hoe lang op de raadsman wordt gewacht, in minuten. -/
@[artikel "28b" 4]
def art28b_wachttijd : Nat := 2 * 60

/-- Art. 28b lid 4: mag het verhoor zonder raadsman beginnen? Na twee uur wachten én alleen als de verdachte alsnog afstand
doet. -/
@[artikel "28b" 4]
def art28b_lid4_beginnen (minutenGewacht : Nat) (alsnogAfstand : Bool) : Bool :=
  decide (art28b_wachttijd ≤ minutenGewacht) && alsnogAfstand

/-- **Komt de advocaat niet, dan begint het verhoor niet vanzelf.** Zonder afstand helpt wachten niet; dan is een beslissing van
art. 28e nodig. -/
theorem art28b_wachtenNietGenoeg (m : Nat) : art28b_lid4_beginnen m false = false := by simp [art28b_lid4_beginnen]

/-- Art. 28c lid 1: de duur van het onderhoud vóór het verhoor, in minuten: een half uur, met hoogstens een half uur
verlenging op verzoek als dat ontoereikend blijkt en het onderzoek zich niet verzet. Ook telefonisch. -/
@[artikel "28c" 1]
def art28c_minuten (ontoereikend verzoek onderzoekVerzetZich : Bool) : Nat :=
  if ontoereikend && verzoek && !onderzoekVerzetZich then 60 else 30

/-- Art. 28d lid 1: kan de raadsman bij het verhoor zijn? Op verzoek, bij wie is aangehouden of voor verhoor op een plaats van
verhoor is uitgenodigd. -/
@[artikel "28d" 1]
def art28d_raadsmanBijVerhoor (v : VerdachteInVerhoor) (uitgenodigdOpPlaatsVanVerhoor verzoek : Bool) : Bool :=
  (v.aangehouden || uitgenodigdOpPlaatsVanVerhoor) && verzoek

/-- Art. 28d lid 1–3: mag de verhorende ambtenaar een verzoek om onderbreking afwijzen? Alleen bij herhaalde verzoeken die de
orde of voortgang verstoren, gemotiveerd in het proces-verbaal. De afwijzing geldt voor dat ene verhoor. -/
@[artikel "28d" 1, artikel "28d" 2, artikel "28d" 3, artikel "28d" 4]
def art28d_onderbrekingAfwijzen (herhaaldeVerzoeken verstoortOrdeOfVoortgang inProcesverbaal : Bool) : Bool :=
  herhaaldeVerzoeken && verstoortOrdeOfVoortgang && inProcesverbaal

/-- Art. 28ab: geen recht op een raadsman bij het verhoor op straat over een aangewezen overtreding waarvoor een strafbeschikking
volgt. -/
@[artikel "28ab"]
def art28ab_geenBijstand (staandeGehouden terPlaatse aangewezenOvertreding strafbeschikkingVolgt : Bool) : Bool :=
  staandeGehouden && terPlaatse && aangewezenOvertreding && strafbeschikkingVolgt

/-- De beperkingen van art. 28e lid 1. -/
@[artikel "28e" 1]
inductive Bijstandsbeperking where
  /-- a: terstond ter plaatse verhoren, zonder bijstand. -/ | terPlaatseVerhoren
  /-- b: beginnen zonder dat een raadsman beschikbaar is. -/ | beginnenZonderRaadsman
  /-- c: beginnen of doorgaan zonder onderhoud vooraf. -/ | zonderOnderhoud
  /-- d: de raadsman niet toelaten. -/ | raadsmanWeren
  deriving DecidableEq, Repr

/-- Art. 28e: mag de hulpofficier zo beslissen? Alleen bij dringende noodzaak, en voor b tot en met d met toestemming van de
officier. Neemt de officier de beslissing zelf (art. 29d), dan is die toestemming vanzelf gegeven. -/
@[artikel "28e" 1, artikel "28e" 2, artikel "28e" 3, artikel "28e" 4, artikel "29d"]
def Bijstandsbeperking.toegestaan (b : Bijstandsbeperking) (noodzaak : Option DringendeNoodzaak)
    (officierBeslistOfStemtIn inProcesverbaal : Bool) : Bool :=
  noodzaak.isSome && inProcesverbaal && (b == .terPlaatseVerhoren || officierBeslistOfStemtIn)

/-- **De ruimste beperking vergt de minste toestemming.** Meteen ter plaatse verhoren, zonder enige bijstand, kan de hulpofficier
alleen; de raadsman later uit het verhoor weren niet. -/
theorem art28e_terPlaatseZonderOfficier (n : DringendeNoodzaak) :
    Bijstandsbeperking.terPlaatseVerhoren.toegestaan (some n) false true = true ∧
    Bijstandsbeperking.raadsmanWeren.toegestaan (some n) false true = false := by cases n <;> decide

/-! ## Art. 29–29f: het verhoor en het einde van de zaak -/

/-- Een verhoor van de verdachte (art. 29–29b). -/
@[artikel "29", artikel "29a", artikel "29b"]
structure Verhoor where
  /-- Art. 29 lid 1: van alles afgezien wat de vrijheid van de verklaring aantast. -/
  zonderOngeoorloofdeDruk : Bool
  /-- Art. 29 lid 2: vooraf meegedeeld dat hij niet hoeft te antwoorden, en dat vastgelegd. -/
  cautieGegeven : Bool
  cautieInProcesverbaal : Bool
  /-- Art. 29a lid 1: tijdstippen, redenen van onderbreking, aanwezigen, en of er opnamen zijn. -/
  verloopVastgelegd : Bool
  /-- Art. 29a lid 2: zo veel mogelijk eigen woorden en vraag-en-antwoord. -/
  eigenWoorden : Bool
  /-- Art. 29a lid 3: gelegenheid tot opmerkingen; niet overgenomen opmerkingen vermeld. -/
  opmerkingenMogelijk : Bool
  /-- Art. 29b: bijstand van een tolk ingeroepen en vermeld. -/
  tolkIngeroepen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 29 en 29b: is het verhoor volgens de regels afgenomen? -/
@[artikel "29" 1, artikel "29" 2, artikel "29b" 1, artikel "29b" 3]
def Verhoor.correct (v : Verhoor) (tolkNodig : Bool) : Bool :=
  v.zonderOngeoorloofdeDruk && v.cautieGegeven && v.cautieInProcesverbaal && (!tolkNodig || v.tolkIngeroepen)

/-- Art. 29a: is het verhoor volgens de regels vastgelegd? -/
@[artikel "29a" 1, artikel "29a" 2, artikel "29a" 3]
def Verhoor.vastgelegd (v : Verhoor) : Bool := v.verloopVastgelegd && v.eigenWoorden && v.opmerkingenMogelijk

/-- Art. 29b lid 2: moet de tolk schriftelijk worden opgeroepen? In het voorbereidende onderzoek mag het mondeling. -/
@[artikel "29b" 2]
def art29b_oproepingSchriftelijk (voorbereidendOnderzoek : Bool) : Bool := !voorbereidendOnderzoek

/-- Art. 29c: de rechterlijk ambtenaar stelt de identiteit vast door vragen; bij twijfel ook door verificatie (art. 27a lid 2).
De verdachte moet daaraan meewerken (lid 2). -/
@[artikel "29c" 1, artikel "29c" 2]
def art29c_handelingen (twijfel vingerafdrukkenVerwerkt : Bool) : List Identiteitshandeling :=
  .vragen :: if twijfel then art27a_lid2_verifieren vingerafdrukkenVerwerkt else []

/-- Art. 29e: wordt de verdachte door het gerecht gehoord? Het gerecht kan het uit eigen beweging; op verzoek moet het, tenzij
het belang van het onderzoek dit verbiedt. Hij kan de stukken inzien (art. 23 lid 5). -/
@[artikel "29e" 1, artikel "29e" 2, artikel "29e" 3]
def art29e_horenVerplicht (verzoek onderzoekVerbiedt : Bool) : Bool := verzoek && !onderzoekVerbiedt

/-- Een verzoek om te verklaren dat de zaak geëindigd is (art. 29f). -/
@[artikel "29f"]
structure VerzoekEindeZaak where
  vervolgingNietVoortgezet : Bool
  /-- Lid 1: verzoek van de verdachte, of voordracht van de rechter-commissaris (art. 180). -/
  verzoekOfVoordracht : Bool
  /-- Lid 2: het openbaar ministerie maakt aannemelijk dat verdere vervolging volgt, en het gerecht houdt aan. -/
  aangehouden : Bool := false
  /-- Lid 3: de bekende rechtstreeks belanghebbende is opgeroepen. -/
  belanghebbendeOpgeroepen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 29f: kan het gerecht nu verklaren dat de zaak geëindigd is? De beschikking wordt onverwijld betekend (lid 4); daarna is
beklag uitgesloten (art. 12l lid 1). -/
@[artikel "29f" 1, artikel "29f" 2, artikel "29f" 3, artikel "29f" 4]
def VerzoekEindeZaak.kanVerklaren (v : VerzoekEindeZaak) : Bool :=
  v.vervolgingNietVoortgezet && v.verzoekOfVoordracht && !v.aangehouden && v.belanghebbendeOpgeroepen

end Wetgeving.WetboekVanStrafvordering
