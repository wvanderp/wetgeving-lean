import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H02.Verkeer
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Horen

/-!
# Awb, afdeling 8.1.5: partijen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:21–8:32a.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-! ## Vertegenwoordiging (art. 8:21–8:25) -/

/-- Iemand die onbekwaam is om in rechte te staan (art. 8:21). -/
@[artikel "8:21"]
structure Onbekwame where
  /-- Lid 2: in staat tot een redelijke waardering van zijn belangen (oordeel). -/
  redelijkeWaardering : Bool
  /-- Er is een wettelijke vertegenwoordiger en die is beschikbaar. -/
  vertegenwoordigerBeschikbaar : Bool
  /-- Er is een wettelijke vertegenwoordiger, beschikbaar of niet. -/
  vertegenwoordigerAanwezig : Bool
  spoed : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:21 lid 2: hij kan zelf optreden. -/
@[artikel "8:21" 2]
def Onbekwame.kanZelfOptreden (o : Onbekwame) : Bool := o.redelijkeWaardering

/-- Art. 8:21 lid 3: de bestuursrechter kan een voorlopige vertegenwoordiger benoemen. "En de zaak spoedeisend is" is
gelezen als eis voor beide gevallen; het kan ook alleen horen bij een vertegenwoordiger die niet beschikbaar is. -/
@[artikel "8:21" 3]
def Onbekwame.kanVoorlopigeVertegenwoordiger (o : Onbekwame) : Bool :=
  (!o.vertegenwoordigerAanwezig || !o.vertegenwoordigerBeschikbaar) && o.spoed

/-- Art. 8:21 lid 3, slot: de benoeming vervalt zodra er een beschikbare wettelijke vertegenwoordiger is. -/
@[artikel "8:21" 3]
def Onbekwame.benoemingVervallen (o : Onbekwame) : Bool := o.vertegenwoordigerAanwezig && o.vertegenwoordigerBeschikbaar

/-- Art. 8:21 lid 1: de wettelijke vertegenwoordiger heeft geen machtiging van de kantonrechter nodig. -/
@[artikel "8:21" 1]
def art8_21_lid1_machtigingKantonrechterNodig : Bool := false

/-- Is een voogd die voor zijn pupil procedeert ontvankelijk? Bij de burgerlijke rechter volgens art. 1:349 van het Burgerlijk Wetboek. -/
@[artikel "8:21" 1]
def art8_21_lid1_voogdOntvankelijk (bijBestuursrechter gemachtigd : Bool) : Bool :=
  (bijBestuursrechter && !art8_21_lid1_machtigingKantonrechterNodig) || BurgerlijkWetboek.art1_349_ontvankelijk gemachtigd false

/-- **Een voogd zonder machtiging kan wel tegen een besluit in beroep, maar geen dagvaarding uitbrengen.** -/
theorem art8_21_lid1_verschil : art8_21_lid1_voogdOntvankelijk true false = true ∧ art8_21_lid1_voogdOntvankelijk false false = false := by decide

/-- De bepalingen van de Faillissementswet die art. 8:22 noemt. -/
@[artikel "8:22" 1]
inductive Faillissementsbepaling where
  | art25_lid1 | art25_lid2 | art27 | art31
  deriving DecidableEq, Repr

vereist Faillissementswet art "25" voor Faillissementsbepaling omdat "art. 8:22: wie voor de boedel procedeert"
vereist Faillissementswet art "27" voor Faillissementsbepaling omdat "art. 8:22: overname door de curator"
vereist Faillissementswet art "31" voor Faillissementsbepaling omdat "art. 8:22: gevolgen voor de boedel"

/-- Art. 8:22: deze bepalingen gelden overeenkomstig bij faillissement, surseance en schuldsanering. Art. 25 lid 2 en 27
niet als partijen al vóór de faillietverklaring voor de zitting waren uitgenodigd. -/
@[artikel "8:22" 1, artikel "8:22" 2]
def Faillissementsbepaling.geldt (insolventie voordienUitgenodigd : Bool) : Faillissementsbepaling → Bool
  | .art25_lid1 | .art31 => insolventie
  | .art25_lid2 | .art27 => insolventie && !voordienUitgenodigd

/-- Wie een bestuursorgaan in het geding vertegenwoordigt (art. 8:23). -/
@[artikel "8:23"]
inductive Orgaanvertegenwoordiger where
  /-- Lid 1: door het college aangewezen leden. -/
  | aangewezenLeden
  /-- Lid 2: een of meer ministers wie het aangaat. -/
  | ministerWieHetAangaat
  /-- Een eenhoofdig orgaan, zoals de burgemeester, procedeert zelf. -/
  | zelf
  deriving DecidableEq, Repr

/-- Art. 8:23. -/
@[artikel "8:23" 1, artikel "8:23" 2]
def art8_23_vertegenwoordiger (kroon college : Bool) : Orgaanvertegenwoordiger :=
  if kroon then .ministerWieHetAangaat else if college then .aangewezenLeden else .zelf

/-- Art. 8:24 en 8:25: iemand kan bijstaan of vertegenwoordigen, tenzij de rechter hem wegens ernstige bezwaren weigerde
of een verlangde machtiging ontbreekt. Een advocaat kan niet worden geweigerd en hoeft geen machtiging te tonen. -/
@[artikel "8:24" 1, artikel "8:24" 2, artikel "8:24" 3, artikel "8:25" 1, artikel "8:25" 3]
def art8_24_kanOptreden (h : Hulppersoon) (geweigerd machtigingVerlangd machtigingOvergelegd : Bool) : Bool :=
  h.advocaat || art2_1_kanOptreden h geweigerd machtigingVerlangd machtigingOvergelegd

/-- Art. 8:25 lid 2: partij en geweigerde persoon horen onverwijld van de weigering en de reden. -/
@[artikel "8:25" 2]
def art8_25_lid2_kennisgegeven (partij persoon redenVermeld : Bool) : Bool := partij && persoon && redenVermeld

/-- Een bestuursorgaan kan van een advocaat een machtiging verlangen (art. 2:1 lid 3), de bestuursrechter niet. -/
theorem art8_24_advocaatZonderMachtiging :
    let a : Hulppersoon := { rol := .gemachtigde, advocaat := true }
    art2_1_kanOptreden a false true false = false ∧ art8_24_kanOptreden a false true false = true := by decide

/-! ## Deelname aan het geding (art. 8:26) -/

/-- Art. 8:26 lid 1: tot de sluiting van het onderzoek ter zitting kan de rechter belanghebbenden als partij toelaten:
ambtshalve, op verzoek van een partij of op hun eigen verzoek. -/
@[artikel "8:26" 1]
def art8_26_lid1_kanToelaten (belanghebbende onderzoekTerZittingGesloten : Bool) : Bool :=
  belanghebbende && !onderzoekTerZittingGesloten

/-- Art. 8:26 lid 2: bij een vermoeden van onbekende belanghebbenden kan de zaak worden aangekondigd in de
Staatscourant. Een ander middel kan ernaast, niet in plaats daarvan. -/
@[artikel "8:26" 2]
def art8_26_lid2_aankondigingInOrde (vermoedenOnbekenden staatscourant : Bool) : Bool :=
  vermoedenOnbekenden && staatscourant

/-! ## Plichten van partijen (art. 8:27–8:31) -/

/-- Waartoe de bestuursrechter een partij kan verplichten. -/
@[artikel "8:27", artikel "8:28", artikel "8:30", artikel "8:31"]
inductive Procesplicht where
  /-- Art. 8:27: na oproeping verschijnen en inlichtingen geven. -/
  | verschijnen
  /-- Art. 8:28: schriftelijk inlichtingen geven. -/
  | schriftelijkeInlichtingen
  /-- Stukken overleggen (art. 8:42 en 8:45). -/
  | stukkenOverleggen
  /-- Art. 8:30: meewerken aan een deskundigenonderzoek (art. 8:47 lid 1). -/
  | meewerkenOnderzoek
  deriving DecidableEq, Repr

/-- Art. 8:28a lid 1: het geding gaat over een bestuurlijke boete en de partij is degene die haar kreeg. -/
@[artikel "8:28a" 1]
structure Boetegeding where
  beroepTegenBoete : Bool
  isBeboete : Bool
  deriving DecidableEq, Repr

/-- Art. 8:27, 8:28, 8:28a en 8:30: moet deze partij doen wat is gevraagd? `overOvertreding`: het gaat om een verklaring
over de overtreding zelf. Verschijnen moet de beboete dus wel; hij hoeft alleen niets over de overtreding te verklaren.
-/
@[artikel "8:27" 1, artikel "8:28", artikel "8:28a" 1, artikel "8:30"]
def Procesplicht.verplicht (b : Boetegeding) (gevraagd overOvertreding : Bool) (p : Procesplicht) : Bool :=
  gevraagd && !((p == .verschijnen || p == .schriftelijkeInlichtingen) && b.beroepTegenBoete && b.isBeboete &&
    overOvertreding)

/-- Art. 8:27 lid 1, 8:28 en 8:30, tweede zin: partijen worden gewezen op hun plicht en op art. 8:31. Art. 8:28a lid 2:
voor het verhoor krijgt de beboete te horen dat hij niet hoeft te antwoorden. -/
@[artikel "8:27" 1, artikel "8:28", artikel "8:28a" 2, artikel "8:30"]
def art8_27_voorlichting (b : Boetegeding) (gewezenOpPlichtEnGevolg gewezenOpZwijgrecht : Bool) : Bool :=
  gewezenOpPlichtEnGevolg && (!(b.beroepTegenBoete && b.isBeboete) || gewezenOpZwijgrecht)

/-- Art. 8:27 lid 2: bij een rechtspersoon kunnen bepaalde bestuurders worden opgeroepen, bij een college bepaalde
leden.
-/
@[artikel "8:27" 2]
def art8_27_lid2_bepaaldePersonen (rechtspersoon college : Bool) : Bool := rechtspersoon || college

/-- Hoe een partij informatie wil afschermen (art. 8:29 lid 1). -/
@[artikel "8:29" 1]
inductive Afscherming where
  /-- De informatie niet geven. -/
  | weigeren
  /-- De informatie wel geven, maar alleen aan de rechter. -/
  | alleenRechter
  deriving DecidableEq, Repr

/-- De omstandigheden waaronder een partij informatie wil afschermen. -/
@[artikel "8:29"]
structure Afschermverzoek where
  soort : Afscherming
  gewichtigeRedenen : Bool
  bestuursorgaan : Bool
  /-- Lid 2: volgens de Wet open overheid zou een verzoek om deze informatie moeten worden ingewilligd. -/
  openbaarVolgensWoo : Bool
  /-- Lid 6: het beroep gaat over een Woo-besluit en dit zijn de stukken waarom is gevraagd. -/
  gevraagdeWooStukken : Bool := false
  /-- Lid 5: de andere partijen geven toestemming om mede op deze informatie uitspraak te doen. -/
  toestemming : Bool := false
  deriving DecidableEq, Repr

vereist WetOpenOverheid voor Afschermverzoek omdat "lid 2 en 6: wat openbaar moet worden gemaakt"

/-- Art. 8:29 lid 2 en 3: de afscherming is gerechtvaardigd. Een bestuursorgaan heeft nooit gewichtige redenen voor wat
het volgens de Woo openbaar zou moeten maken. De Woo-stukken van lid 6 ziet altijd alleen de rechter. -/
@[artikel "8:29" 1, artikel "8:29" 2, artikel "8:29" 3, artikel "8:29" 6]
def Afschermverzoek.gerechtvaardigd (a : Afschermverzoek) : Bool :=
  (a.gevraagdeWooStukken && a.soort == .alleenRechter) ||
    (a.gewichtigeRedenen && !(a.bestuursorgaan && a.openbaarVolgensWoo))

/-- Wat er na de beslissing gebeurt (art. 8:29 lid 4 en 5). -/
@[artikel "8:29" 4, artikel "8:29" 5]
inductive Afschermgevolg where
  /-- De plicht om de informatie te geven blijft; wie weigert, valt onder art. 8:31. -/
  | plichtBlijft
  /-- Lid 4: de plicht vervalt. -/
  | plichtVervalt
  /-- Lid 5: de rechter kan mede op deze informatie uitspraak doen. -/
  | uitspraakMedeOpGrondslag
  /-- Lid 5: zonder toestemming gaat de zaak naar een andere kamer. -/
  | andereKamer
  deriving DecidableEq, Repr

/-- Art. 8:29 lid 4–6. Bij gevraagde Woo-stukken is de toestemming er van rechtswege. -/
@[artikel "8:29" 4, artikel "8:29" 5, artikel "8:29" 6]
def Afschermverzoek.gevolg (a : Afschermverzoek) : Afschermgevolg :=
  if !a.gerechtvaardigd then .plichtBlijft
  else match a.soort with
    | .weigeren => .plichtVervalt
    | .alleenRechter => if a.toestemming || a.gevraagdeWooStukken then .uitspraakMedeOpGrondslag else .andereKamer

/-- In een Woo-zaak kan een partij niet met een geweigerde toestemming een andere kamer afdwingen. -/
theorem art8_29_wooNooitAndereKamer (a : Afschermverzoek) (h : a.gevraagdeWooStukken = true) :
    a.gevolg ≠ .andereKamer := by
  obtain ⟨s, g, b, o, w, t⟩ := a
  cases h; cases s <;> cases g <;> cases b <;> cases o <;> cases t <;> decide

/-- Art. 8:31: komt een partij een van deze plichten niet na, dan kan de rechter daaruit de gevolgtrekkingen maken die
hem geraden voorkomen. -/
@[artikel "8:31"]
def art8_31_gevolgtrekking (b : Boetegeding) (gevraagd overOvertreding nagekomen : Bool) (p : Procesplicht) : Bool :=
  p.verplicht b gevraagd overOvertreding && !nagekomen

/-- Uit zwijgen over de overtreding mag de rechter op grond van art. 8:31 niets afleiden. -/
theorem art8_31_zwijgrecht (n : Bool) :
    art8_31_gevolgtrekking ⟨true, true⟩ true true n .verschijnen = false ∧
      art8_31_gevolgtrekking ⟨true, true⟩ true true n .schriftelijkeInlichtingen = false := by cases n <;> decide

/-! ## Kennisneming van stukken (art. 8:32 en 8:32a) -/

/-- Waarom een partij stukken niet zelf mag zien (art. 8:32). -/
@[artikel "8:32"]
inductive Inzagebeperking where
  /-- Lid 1: vrees voor schade aan haar eigen gezondheid. -/
  | gezondheidPartij
  /-- Lid 2: onevenredige schade aan de persoonlijke levenssfeer van een ander. -/
  | levenssfeerAnder
  deriving DecidableEq, Repr

/-- Art. 8:32: is inzage voorbehouden, dan mag alleen een gemachtigde de stukken zien die advocaat of arts is of
bijzondere toestemming heeft. -/
@[artikel "8:32" 1, artikel "8:32" 2]
def art8_32_magInzien (beperking : Option Inzagebeperking) (gemachtigde advocaatOfArts bijzondereToestemming : Bool) :
    Bool := beperking.isNone || (gemachtigde && (advocaatOfArts || bijzondereToestemming))

/-- Art. 8:32a: stukken kunnen buiten beschouwing blijven als een partij op verzoek van de rechter niet aangeeft welke
stelling zij ondersteunen en welk onderdeel daarvoor van belang is. -/
@[artikel "8:32a"]
def art8_32a_magBuitenBeschouwing (verzoekGedaan stellingAangegeven onderdeelAangegeven : Bool) : Bool :=
  verzoekGedaan && !(stellingAangegeven && onderdeelAangegeven)

end Wetgeving.Awb
