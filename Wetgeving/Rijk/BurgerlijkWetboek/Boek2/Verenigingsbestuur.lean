import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsvergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Openbaarmaking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening

/-!
# Burgerlijk Wetboek Boek 2: het bestuur, toezicht en de stukken van de vereniging

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:44a is nog niet in werking; het staat in `Boek2/Bestuurstaken.lean`. Het belang waarnaar bestuurders en commissarissen zich
richten (2:44 lid 3 en 2:47 lid 2) en de aansprakelijkheid van art. 2:50a staan in `Boek2/NvBestuur.lean`, de informatie voor de raad
(2:47 lid 10 en 11) en zijn taken in `Boek2/NvToezicht.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:41a: op de afdeling zonder rechtspersoonlijkheid met een bestuur en
algemene vergadering werken art. 2:37–2:41 overeenkomstig. Het afdelingsreglement
kan daarbij de plaats van de statuten innemen. -/
@[artikel "2:41a"]
def art2_41a_afdeling (afdelingRechtspersoon heeftVergadering heeftBestuur : Bool) : Bool :=
  !afdelingRechtspersoon && heeftVergadering && heeftBestuur

/-- Art. 2:41a: een regeling die art. 2:37–2:41 aan de statuten overlaten, geldt: "hetgeen in die artikelen omtrent de statuten is
bepaald, kan in een afdelingsreglement worden neergelegd", maar alleen voor zo'n afdeling. -/
@[artikel "2:41a"]
def art2_41a_regelingGeldt (afdelingRechtspersoon heeftVergadering heeftBestuur inStatuten inAfdelingsreglement : Bool) : Bool :=
  inStatuten || (art2_41a_afdeling afdelingRechtspersoon heeftVergadering heeftBestuur && inAfdelingsreglement)

/-- Een afdeling zonder eigen rechtspersoonlijkheid maar met de beide organen
is bij het verzoek tot bijeenroeping gebonden aan art. 2:41. **Haar reglement kan de drempel voor dat verzoek verlagen tot vijf van de
honderd stemmen**; bij een afdeling die zelf rechtspersoon is, moet dat in haar statuten staan. -/
theorem art2_41a_oproepAfdeling :
    let d := Datum.nr ⟨2026, 9, 1⟩
    let drempel (rechtspersoon : Bool) := if art2_41a_regelingGeldt rechtspersoon true true false true then some 5 else none
    art2_41_verzoek d (d + 15) 5 100 (drempel false) true false false false false = (some (d + 28), true) ∧
    art2_41_verzoek d (d + 15) 5 100 (drempel true) true false false false false = (none, false) ∧
    art2_41a_regelingGeldt true true true true false = true ∧ art2_41a_afdeling false true true = true ∧
    art2_41a_afdeling false false true = false ∧ art2_41a_afdeling false true false = false := by decide +kernel

/-- Een handeling van het bestuur, voor de grens van art. 2:44 lid 2. -/
@[artikel "2:44" 2]
inductive Bestuurshandeling where
  /-- Een overeenkomst "tot verkrijging, vervreemding en bezwaring van registergoederen". -/
  | registergoed
  /-- De vereniging verbindt zich "als borg of hoofdelijk medeschuldenaar". -/
  | borgOfMedeschuldenaar
  /-- Zij maakt zich voor een derde sterk. -/
  | sterkMaken
  /-- Zij stelt zekerheid voor de schuld van een ander. -/
  | zekerheidVoorAnder
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:44 lid 2: het bestuur mag dit "Slechts indien dit uit de statuten voortvloeit". -/
@[artikel "2:44" 2]
def Bestuurshandeling.bijzonder (h : Bestuurshandeling) : Bool := h != .anders

/-- Art. 2:44 lid 1 en 2: (het bestuur mag besluiten, het mag de vereniging hiervoor vertegenwoordigen). Een bijzondere overeenkomst
(`Bestuurshandeling.bijzonder`) vraagt een grondslag in de statuten. Uitsluiting en beperkingen gelden "mede voor de bevoegdheid tot
vertegenwoordiging … ter zake van deze handelingen", tenzij de statuten anders bepalen; bij elke andere handeling werken zij alleen intern. -/
@[artikel "2:44" 1, artikel "2:44" 2]
def art2_44_bestuursbevoegdheid (bijzondereOvereenkomst statutairToegekend binnenBeperkingen
    andersVoorVertegenwoordiging : Bool) : Bool × Bool :=
  let besluiten := binnenBeperkingen && (!bijzondereOvereenkomst || statutairToegekend)
  (besluiten, besluiten || !bijzondereOvereenkomst || andersVoorVertegenwoordiging)

/-- Een lid van het orgaan bij een besluit. -/
@[artikel "2:44" 6, artikel "2:47" 7, artikel "2:129" 6, artikel "2:140" 5]
structure Orgaanlid where
  /-- "een direct of indirect persoonlijk belang … dat tegenstrijdig is met" het belang van de rechtspersoon en haar onderneming of organisatie. -/
  tegenstrijdigBelang : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:44 lid 6 en 2:47 lid 7: hij "neemt niet deel aan de beraadslaging en besluitvorming" bij een tegenstrijdig belang. -/
@[artikel "2:44" 6, artikel "2:47" 7]
def Orgaanlid.doetMee (l : Orgaanlid) : Bool := !l.tegenstrijdigBelang

/-- Art. 2:44 lid 6 en 2:47 lid 7: wie besluit. "Wanneer hierdoor geen" besluit kan worden genomen, gaat een bestuursbesluit naar de
raad van commissarissen, en een besluit van de raad of zonder raad naar de algemene vergadering, tenzij de statuten anders bepalen.
`minimum`: zoveel leden moeten volgens de statuten ten minste meedoen. Waren er zonder het tegenstrijdige belang ook al te weinig, dan komt
het niet "hierdoor" en schuift er niets door. -/
@[artikel "2:44" 6, artikel "2:47" 7]
def art2_44_en_47_beslisser (bestuursbesluit : Bool) (leden : List Orgaanlid)
    (raadAanwezig statutenWijzenAnderAan : Bool) (minimum : Nat := 1) : OrgaanVereniging :=
  let nodig := max 1 minimum
  if nodig ≤ leden.length ∧ (leden.filter (·.doetMee)).length < nodig then
    if bestuursbesluit && raadAanwezig then .raadVanCommissarissen
    else if statutenWijzenAnderAan then .statutairAangewezen else .algemeneVergadering
  else if bestuursbesluit then .bestuur else .raadVanCommissarissen

/-- Art. 2:44 lid 4 en 2:47 lid 4: een bestuurder of commissaris heeft één stem, of meer als de statuten hem met naam of functie noemen,
maar dan "niet meer stemmen … dan de andere … tezamen". Leeskeuze: die grens gaat alleen over meervoudig stemrecht, want art. 2:47 lid 1
staat een raad van één persoon toe. Letterlijk zou een enig lid nooit kunnen stemmen. -/
@[artikel "2:44" 4, artikel "2:47" 4]
def art2_44_en_47_stemmen (stemmenVanEen stemmenAnderen : Nat) (meervoudigeStemStatutair : Bool) : Bool :=
  decide (stemmenVanEen ≤ 1) || (meervoudigeStemStatutair && decide (stemmenVanEen ≤ stemmenAnderen))

/-- Art. 2:44 lid 5 en 2:47 lid 5: (de statuten zijn in orde, wie invalt geldt als bestuurder of commissaris). De statuten "bevatten
voorschriften" voor het geval dat allen ontbreken, ook zolang dat niet speelt; voor het ontbreken van enkelen kunnen zij dat doen. Wie
volgens een van die regelingen is aangewezen, wordt voor deze daden gelijkgesteld, ook als de andere regeling ontbreekt. -/
@[artikel "2:44" 5, artikel "2:47" 5]
def art2_44_en_47_belet (geregeldVoorAllen aangewezenVolgensRegeling : Bool) : Bool × Bool :=
  (geregeldVoorAllen, aangewezenVolgensRegeling)

/-- Art. 2:44 lid 7 en 8: de algemene vergadering kan bezoldigen behoudens
statutaire uitzondering. Bestuurders hebben een raadgevende stem. -/
@[artikel "2:44" 7, artikel "2:44" 8]
def art2_44_adviesEnBezoldiging (isBestuurder statutenAnders : Bool) : Bool × Bool :=
  (isBestuurder, isBestuurder && !statutenAnders)

/-- **Een intern bedrag is geen excuus tegenover de leverancier.** Koopt het bestuur voor meer stoelen dan het mag, dan is de vereniging
toch gebonden; bij een huis of borgtocht zonder grondslag in de statuten niet. -/
theorem art2_44_bijzondereHandelingen (h : Bestuurshandeling) :
    (art2_44_bestuursbevoegdheid h.bijzonder false true false = (false, false) ↔ h ≠ .anders) ∧
    art2_44_bestuursbevoegdheid h.bijzonder true true false = (true, true) ∧
    art2_44_bestuursbevoegdheid Bestuurshandeling.anders.bijzonder false false false = (false, true) ∧
    art2_44_bestuursbevoegdheid Bestuurshandeling.registergoed.bijzonder true false false = (false, false) ∧
    art2_44_bestuursbevoegdheid Bestuurshandeling.registergoed.bijzonder false true true =
      (false, true) := by cases h <;> decide

/-- **Een raad van één commissaris kan gewoon besluiten**, maar extra stemmen gaan nooit boven die van de anderen samen.
Doet niemand in het bestuur meer mee door een tegenstrijdig belang, dan komt de raad vóór de algemene vergadering. Zo ook als er
één overblijft en de statuten er twee eisen, maar een bestuur dat leeg of al te klein was, schuift zo niets door. Statuten zonder
vervangingsregeling zijn niet in orde, ook als niemand ziek is. -/
theorem art2_44_bestuurEnBelang (r s : Bool) :
    art2_44_en_47_stemmen 1 0 false = true ∧ art2_44_en_47_stemmen 2 0 true = false ∧
    art2_44_en_47_stemmen 7 6 true = false ∧ art2_44_en_47_stemmen 6 6 true = true ∧
    art2_44_en_47_stemmen 2 6 false = false ∧
    art2_44_en_47_belet false false = (false, false) ∧ art2_44_en_47_belet false true = (false, true) ∧
    art2_44_en_47_beslisser true [⟨true⟩, ⟨false⟩] r s = .bestuur ∧
    art2_44_en_47_beslisser true [⟨true⟩, ⟨true⟩] true s = .raadVanCommissarissen ∧
    art2_44_en_47_beslisser true [⟨true⟩] false true = .statutairAangewezen ∧
    art2_44_en_47_beslisser false [⟨true⟩] r false = .algemeneVergadering ∧
    art2_44_en_47_beslisser false [⟨false⟩] r s = .raadVanCommissarissen ∧
    art2_44_en_47_beslisser true [⟨true⟩, ⟨false⟩] true s 2 = .raadVanCommissarissen ∧
    art2_44_en_47_beslisser true [⟨true⟩, ⟨false⟩, ⟨false⟩] true s 2 = .bestuur ∧
    art2_44_en_47_beslisser true [⟨true⟩] true s 0 = .raadVanCommissarissen ∧
    art2_44_en_47_beslisser true [⟨false⟩] r s 2 = .bestuur ∧ art2_44_en_47_beslisser true [] r s = .bestuur ∧
    art2_44_adviesEnBezoldiging true true = (true, false) := by cases r <;> cases s <;> decide

/-! ## Vertegenwoordigen (art. 2:45), voor elke rechtspersoon -/

/-- Wie namens een vereniging, nv of andere rechtspersoon tekent. -/
@[artikel "2:45" 1, artikel "2:45" 2, artikel "2:45" 4, artikel "2:130" 1, artikel "2:130" 2, artikel "2:130" 4]
inductive Ondertekenaar where
  | helBestuur
  | bestuurder
  /-- Een ander aan wie de statuten de bevoegdheid geven, of niet. -/
  | anderVolgensStatuten (toegekend : Bool)
  deriving DecidableEq, Repr

/-- Een beperking van de bevoegdheid van bestuurders. -/
@[artikel "2:45" 2, artikel "2:45" 3, artikel "2:130" 2, artikel "2:130" 3]
inductive Tekenbeperking where
  | geen
  /-- Alleen het bestuur en bepaalde bestuurders; deze bestuurder niet. -/
  | bestuurderUitgesloten
  /-- Alleen samen met een ander. `medewerking`: die ander tekende mee. -/
  | samenMetAnder (medewerking : Bool)
  /-- Een grens zoals "tot € 10.000", die met deze handeling is overschreden. De wet kent haar niet voor bestuurders; aan een ander kunnen de statuten zo'n beperkte bevoegdheid wel geven. -/
  | bedragsgrens
  deriving DecidableEq, Repr

/-- Art. 2:130 lid 1–4: is de nv gebonden? De bevoegdheid is onbeperkt en onvoorwaardelijk. Alleen een beperking die de wet toelaat werkt, alleen de nv kan haar inroepen, en tegen een onkundige wederpartij pas als zij is gepubliceerd (art. 2:6 lid 2).
Hetzelfde geldt voor een beperking bij "anderen dan bestuurders, aan wie die bevoegdheid bij de statuten is toegekend" (art. 2:6 lid 2, tweede zin); voor hen werkt ook een bedragsgrens. -/
@[artikel "2:130" 1, artikel "2:130" 2, artikel "2:130" 3, artikel "2:130" 4, artikel "2:6" 2]
def Ondertekenaar.bindt (o : Ondertekenaar) (b : Tekenbeperking) (vennootschapRoeptIn wederpartijWist : Bool)
    (gepubliceerd : Option Dag) (d : Dag) : Bool :=
  let werkt := vennootschapRoeptIn && art2_6_tegenwerpelijk true wederpartijWist gepubliceerd d
  match o with
  | .helBestuur => true
  | .anderVolgensStatuten t => t && match b with
    | .geen | .bestuurderUitgesloten => true
    | .bedragsgrens => !werkt
    | .samenMetAnder m => m || !werkt
  | .bestuurder => match b with
    | .geen | .bedragsgrens => true
    | .bestuurderUitgesloten => !werkt
    | .samenMetAnder m => m || !werkt

/-- Wat het bestuur van een vereniging doet, en wat de statuten daarover zeggen (art. 2:44 lid 1 en 2). -/
@[artikel "2:44" 2]
structure Handelingsbevoegdheid where
  handeling : Bestuurshandeling := .anders
  statutairToegekend : Bool := false
  binnenBeperkingen : Bool := true
  /-- De statuten laten uitsluiting en beperkingen niet voor de vertegenwoordiging gelden. -/
  andersVoorVertegenwoordiging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:44 lid 2: deze handeling valt binnen de vertegenwoordigingsbevoegdheid. -/
@[artikel "2:44" 2]
def Handelingsbevoegdheid.vertegenwoordigen (h : Handelingsbevoegdheid) : Bool :=
  (art2_44_bestuursbevoegdheid h.handeling.bijzonder h.statutairToegekend h.binnenBeperkingen h.andersVoorVertegenwoordiging).2

/-- Art. 2:45 lid 1–4: is de vereniging gebonden? Het bestuur vertegenwoordigt haar, een bestuurder of een ander alleen als de statuten hem
de bevoegdheid geven. Zij is voor bestuur en bestuurders "onbeperkt en onvoorwaardelijk, voor zover uit de wet niet anders voortvloeit":
alleen een medewerkingseis voor een bestuurder en de grens van art. 2:44 lid 2 werken. Die grens geldt voor "de bevoegdheid tot
vertegenwoordiging van de vereniging", dus voor ieder die tekent; bij zo'n handeling werkt ook een maximumbedrag. Zo'n beperking kan "slechts door de vereniging
worden ingeroepen", en tegen een onkundige wederpartij pas als zij openbaar is (art. 2:6 lid 2). -/
@[artikel "2:45" 1, artikel "2:45" 2, artikel "2:45" 3, artikel "2:45" 4]
def art2_45_vertegenwoordigt (o : Ondertekenaar) (statutenGevenBestuurder : Bool) (b : Tekenbeperking)
    (h : Handelingsbevoegdheid)
    (verenigingRoeptIn wederpartijWist : Bool) (openbaar : Option Dag) (d : Dag) : Bool :=
  let binnenLid2 := Handelingsbevoegdheid.vertegenwoordigen { h with binnenBeperkingen := h.binnenBeperkingen && b != .bedragsgrens }
  (o != .bestuurder || statutenGevenBestuurder) && o.bindt b verenigingRoeptIn wederpartijWist openbaar d &&
    (binnenLid2 || !(verenigingRoeptIn && art2_6_tegenwerpelijk true wederpartijWist openbaar d))

/-- Art. 2:46: rechten bedingen kan behoudens statutaire uitsluiting, verplichtingen
voor leden aangaan alleen met uitdrukkelijke statutaire toestemming. Een lid
kan zich verzetten tegen nakoming en schadevergoeding die de vereniging voor hem vordert. -/
@[artikel "2:46"]
def art2_46_leden (statutenSluitenRechtenUit uitdrukkelijkeMachtiging lidVerzetZich : Bool) : Bool × Bool × Bool :=
  (!statutenSluitenRechtenUit, uitdrukkelijkeMachtiging, !statutenSluitenRechtenUit && !lidVerzetZich)

/-- **Koopt het bestuur een clubhuis zonder dat de statuten dat toelaten, dan kan de vereniging daarvan af**, als de statuten in het
register staan of de verkoper het wist. De verkoper zelf kan zich er niet op beroepen. Een maximumbedrag werkt bij het clubhuis wel en bij
stoelen niet, en een tweede handtekening alleen bij een losse bestuurder. Ook een gemachtigde volgens de statuten kan het clubhuis niet kopen. -/
theorem art2_45_clubhuis (d : Dag) :
    let huis : Handelingsbevoegdheid := { handeling := .registergoed }
    let stoelen : Handelingsbevoegdheid := { binnenBeperkingen := false }
    art2_45_vertegenwoordigt .helBestuur false .geen huis true false (some d) d = false ∧
    art2_45_vertegenwoordigt .helBestuur false .geen huis true false none d = true ∧
    art2_45_vertegenwoordigt .helBestuur false .geen huis true true none d = false ∧
    art2_45_vertegenwoordigt .helBestuur false .geen huis false true (some d) d = true ∧
    art2_45_vertegenwoordigt .helBestuur false .geen { huis with statutairToegekend := true } true true
      (some d) d = true ∧
    art2_45_vertegenwoordigt .helBestuur false .bedragsgrens stoelen true true (some d) d = true ∧
    art2_45_vertegenwoordigt .helBestuur false .bedragsgrens { huis with statutairToegekend := true } true true
      (some d) d = false ∧
    art2_45_vertegenwoordigt .helBestuur false .geen { huis with statutairToegekend := true, binnenBeperkingen := false }
      true true (some d) d = false ∧
    art2_45_vertegenwoordigt (.anderVolgensStatuten true) false .geen huis true true (some d) d = false ∧
    art2_45_vertegenwoordigt (.anderVolgensStatuten true) false .geen { huis with statutairToegekend := true } true true
      (some d) d = true ∧
    art2_45_vertegenwoordigt .bestuurder true (.samenMetAnder false) {} true false (some d) d = false ∧
    art2_45_vertegenwoordigt .bestuurder true (.samenMetAnder false) {} false false (some d) d = true ∧
    art2_45_vertegenwoordigt .helBestuur true (.samenMetAnder false) {} true true (some d) d = true ∧
    art2_45_vertegenwoordigt .bestuurder false .geen {} false false none d = false ∧
    art2_45_vertegenwoordigt (.anderVolgensStatuten true) false .geen {} false false none d = true ∧
    art2_45_vertegenwoordigt (.anderVolgensStatuten false) false .geen {} false false none d = false := by
  simp [art2_45_vertegenwoordigt, Ondertekenaar.bindt, Handelingsbevoegdheid.vertegenwoordigen, Bestuurshandeling.bijzonder,
    art2_44_bestuursbevoegdheid, art2_6_tegenwerpelijk]

/-- Een vereniging kan zonder statutaire machtiging wel rechten voor het lid
bedingen, maar geen verplichtingen voor hem aangaan. Verzet het lid zich, dan vordert zij niets voor hem. -/
theorem art2_46_rechtenVoorLeden :
    art2_46_leden false false false = (true, false, true) ∧
    art2_46_leden false false true = (true, false, false) ∧
    art2_46_leden true true false = (false, true, false) := by decide

/-- Art. 2:47 lid 1: de vereniging heeft een raad van commissarissen: de statuten bepalen het, de taken zijn niet verdeeld volgens
art. 2:44a, en hij bestaat "uit een of meer natuurlijke personen". -/
@[artikel "2:47" 1]
def art2_47_bestaat (statutair ingesteldMonistischBestuur alleLedenNatuurlijkePersonen : Bool)
    (zetels : Nat) : Bool :=
  statutair && !ingesteldMonistischBestuur && alleLedenNatuurlijkePersonen && decide (0 < zetels)

/-- Art. 2:47 lid 3: de raad kan deze bestuurder "te allen tijde" schorsen: hij is door de algemene vergadering benoemd en de statuten
bepalen niet anders. -/
@[artikel "2:47" 3]
def art2_47_kanSchorsen (raadBestaat : Bool) (benoemer : OrgaanVereniging) (statutenAnders : Bool) : Bool :=
  raadBestaat && benoemer == .algemeneVergadering && !statutenAnders

/-- Art. 2:47 lid 3, tweede zin: de laatste schorsing werkt op dag `d`: de algemene vergadering heeft haar sindsdien niet opgeheven. -/
@[artikel "2:47" 3]
def art2_47_schorsingLoopt (geschorstOp opgehevenOp : Option Dag) (d : Dag) : Bool :=
  geschorstOp.any fun g => decide (g ≤ d) && !opgehevenOp.any fun o => decide (g ≤ o ∧ o ≤ d)

/-- Art. 2:47 lid 8 en 9: (de algemene vergadering kan commissarissen bezoldigen, zij hebben daar een raadgevende stem). Het eerste tenzij
de statuten anders bepalen, het tweede tenzij de statuten hun stemrecht geven. -/
@[artikel "2:47" 8, artikel "2:47" 9]
def art2_47_bezoldigingEnAdvies (statutenTegenBezoldiging statutenGevenStemrecht : Bool) : Bool × Bool :=
  (!statutenTegenBezoldiging, !statutenGevenStemrecht)

/-- De gegevens van een kandidaat-commissaris in de voordracht of aanbeveling. -/
@[artikel "2:47a" 2]
structure Kandidaatgegevens where
  leeftijd : Bool := true
  beroep : Bool := true
  /-- De (vroegere) betrekkingen die voor de taak van belang zijn. -/
  betrekkingen : Bool := true
  /-- Waar hij al commissaris is: de rechtspersoon en haar groep, als nummers. -/
  commissariaten : List (Nat × Option Nat) := []
  genoemdeRechtspersonen : List Nat := []
  genoemdeGroepen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 2:47a lid 2: de gegevens zijn volledig. Elk commissariaat is genoemd; bij rechtspersonen "die tot een zelfde groep behoren" is de
naam van de groep genoeg. -/
@[artikel "2:47a" 2]
def Kandidaatgegevens.volledig (k : Kandidaatgegevens) : Bool :=
  k.leeftijd && k.beroep && k.betrekkingen &&
    k.commissariaten.all fun (r, groep) => k.genoemdeRechtspersonen.contains r ||
    groep.any fun g => k.genoemdeGroepen.contains g && decide (2 ≤ (k.commissariaten.filter (·.2 == some g)).length)

/-- Art. 2:47a lid 2: de voordracht of aanbeveling is in orde: met de gegevens (`Kandidaatgegevens.volledig`), gemotiveerd, en bij
herbenoeming met oog voor hoe hij zijn taak vervulde. Bij een benoeming zonder voordracht of aanbeveling geldt dit niet. -/
@[artikel "2:47a" 2]
def art2_47a_voordracht (gegevensVermeld gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool :=
  gegevensVermeld && gemotiveerd && (!herbenoeming || functionerenMeegewogen)

/-- Art. 2:47a lid 1: de benoeming van een commissaris volgt art. 2:37. `none`: dat artikel geldt niet, want hij is bij de akte van
oprichting aangewezen of wordt volgens art. 2:63f benoemd. -/
@[artikel "2:47a" 1]
def art2_47a_benoeming (bijAkteVanOprichting volgensArt63f : Bool) (b : Verenigingsbenoeming) : Option Bool :=
  if bijAkteVanOprichting || volgensArt63f then none else some (art2_37_benoeming b)

/-- Art. 2:47a lid 1, tweede zin: ook schorsing en ontslag volgen art. 2:37 (lid 6): wie hem benoemde, kan het. `none`: art. 2:63f regelt
de benoeming. -/
@[artikel "2:47a" 1]
def art2_47a_schorsingOfOntslag (volgensArt63f : Bool) (door benoemer : OrgaanVereniging) : Option Bool :=
  if volgensArt63f then none else some (art2_37_ontslagEnFuncties door benoemer false).1

/-- **De raad kan een bestuurder opnieuw schorsen nadat de algemene vergadering de eerste schorsing ophief.** Wie door een ander orgaan is
benoemd, valt buiten zijn bereik. Commissarissen adviseren in de vergadering, of stemmen als de statuten dat zeggen, maar niet allebei. -/
theorem art2_47_schorsen (d : Dag) (stem : Bool) :
    art2_47_kanSchorsen (art2_47_bestaat true false true 1) .algemeneVergadering false = true ∧
    art2_47_kanSchorsen (art2_47_bestaat true false true 1) .statutairAangewezen false = false ∧
    art2_47_kanSchorsen (art2_47_bestaat true false true 1) .algemeneVergadering true = false ∧
    art2_47_kanSchorsen (art2_47_bestaat true false true 0) .algemeneVergadering false = false ∧
    art2_47_bestaat true true true 1 = false ∧ art2_47_bestaat true false false 1 = false ∧
    art2_47_bestaat false false true 1 = false ∧
    art2_47_schorsingLoopt none none d = false ∧ art2_47_schorsingLoopt (some d) (some d) d = false ∧
    art2_47_schorsingLoopt (some d) none d = true ∧ art2_47_schorsingLoopt (some d) (some (d + 1)) (d + 1) = false ∧
    art2_47_schorsingLoopt (some (d + 2)) (some (d + 1)) (d + 2) = true ∧
    art2_47_bezoldigingEnAdvies true stem = (false, !stem) ∧ (art2_47_bezoldigingEnAdvies false stem).1 = true ∧
    decide (0 < AlvDeelnemer.stemmen { isLid := false, anderOrgaanMetStatutairStemrecht := stem }) =
      !(art2_47_bezoldigingEnAdvies false stem).2 := by
  cases stem <;> simp [art2_47_kanSchorsen, art2_47_bestaat, art2_47_schorsingLoopt, art2_47_bezoldigingEnAdvies, AlvDeelnemer.stemmen] <;> decide

/-- **De eerste commissaris, uit de akte van oprichting, heeft geen voordracht nodig.** Bij een latere kandidaat moet elk commissariaat
erbij staan; twee in dezelfde groep mogen onder de naam van de groep. Een ongemotiveerde herbenoeming voldoet niet. -/
theorem art2_47a_kandidaat :
    let k : Kandidaatgegevens := { commissariaten := [(1, some 9), (2, some 9)], genoemdeGroepen := [9] }
    art2_47a_benoeming true false { doorVergadering := false } = none ∧ art2_47a_benoeming false true {} = none ∧
    art2_47a_benoeming false false {} = some true ∧ art2_47a_benoeming false false { isLid := false } = some false ∧
    art2_47a_schorsingOfOntslag false .algemeneVergadering .algemeneVergadering = some true ∧
    art2_47a_schorsingOfOntslag false .bestuur .algemeneVergadering = some false ∧
    art2_47a_schorsingOfOntslag true .algemeneVergadering .algemeneVergadering = none ∧
    k.volledig = true ∧ ({ k with genoemdeGroepen := [] } : Kandidaatgegevens).volledig = false ∧
    ({ k with commissariaten := [(1, some 9)] } : Kandidaatgegevens).volledig = false ∧
    ({ k with commissariaten := [(1, some 9)], genoemdeRechtspersonen := [1] } : Kandidaatgegevens).volledig = true ∧
    ({ k with commissariaten := [(1, none), (2, none)], genoemdeRechtspersonen := [1] } : Kandidaatgegevens).volledig = false ∧
    ({ k with commissariaten := [] } : Kandidaatgegevens).volledig = true ∧
    ({ k with leeftijd := false } : Kandidaatgegevens).volledig = false ∧
    ({ k with beroep := false } : Kandidaatgegevens).volledig = false ∧
    ({ k with betrekkingen := false } : Kandidaatgegevens).volledig = false ∧
    art2_47a_voordracht k.volledig true false false = true ∧ art2_47a_voordracht k.volledig false true true = false ∧
    art2_47a_voordracht k.volledig true true false = false ∧
    art2_47a_voordracht false true false false = false := by decide

/-- Art. 2:48 lid 1: de laatste dag voor de algemene vergadering over de stukken: "binnen zes maanden na afloop van het boekjaar", tenzij
de algemene vergadering die termijn verlengt. Verkorten kan zij haar niet. -/
@[artikel "2:48" 1]
def art2_48_uiterlijk (eindeBoekjaar : Dag) (verlengdTot : Option Dag) : Dag :=
  let wettelijk := maandenNaAfloop eindeBoekjaar 6
  max wettelijk (verlengdTot.getD wettelijk)

/-- Art. 2:48 lid 1 en 2:49 lid 4: het bestuur kwam zijn plicht na. Op een vergadering na het boekjaar en binnen de termijn brengt het
bestuursverslag uit en legt het balans en staat van baten en lasten met toelichting over, ondertekend of met de reden waarom een
handtekening ontbreekt. Voor een vereniging als bedoeld in art. 2:360 lid 3 geldt dit niet; voor haar geldt art. 2:49. -/
@[artikel "2:48" 1, artikel "2:49" 4]
def art2_48_gewoneStukken (f : Ondernemingsfeiten) (eindeBoekjaar : Dag) (vergadering verlengdTot : Option Dag)
    (bestuursverslag balansEnStaatMetToelichting ondertekendOfRedenGemeld : Bool) : Bool :=
  art2_360_titel9 f .vereniging || (vergadering.any (fun v => decide (eindeBoekjaar < v ∧
  v ≤ art2_48_uiterlijk eindeBoekjaar verlengdTot)) &&
    bestuursverslag && balansEnStaatMetToelichting && ondertekendOfRedenGemeld)

/-- Art. 2:48 lid 1, slot: "Na verloop van de termijn kan ieder lid" in rechte vorderen dat de bestuurders dit alsnog doen. -/
@[artikel "2:48" 1]
def art2_48_kanVorderen (f : Ondernemingsfeiten) (isLid nagekomen : Bool) (eindeBoekjaar : Dag)
    (verlengdTot : Option Dag) (d : Dag) : Bool :=
  !art2_360_titel9 f .vereniging && isLid && !nagekomen && decide (art2_48_uiterlijk eindeBoekjaar verlengdTot < d)

/-- Art. 2:48 lid 3: bij de staat van baten en lasten staat de netto-omzet van ondernemingen die in het handelsregister moeten staan. -/
@[artikel "2:48" 3]
def art2_48_omzetVoldaan (f : Ondernemingsfeiten) (omzetVermeld : Bool) : Bool := !f.inHandelsregister || omzetVermeld

/-- Art. 2:48 lid 2 en 2:49 lid 4: zonder raad en accountantsverklaring is een
kascommissie van ten minste twee leden nodig. Bestuurders mogen er niet in
zitten en het bestuur moet de benodigde inzage en inlichtingen verschaffen. -/
@[artikel "2:48" 2, artikel "2:49" 4]
def art2_48_kascommissie (raadAanwezig : Bool) (verklaring : Option Controleverklaring)
    (leden : Nat) (geenBestuurders inlichtingenEnInzage verslag : Bool) : Bool :=
  raadAanwezig || verklaring.any (·.door.bevoegd) ||
    (decide (2 ≤ leden) && geenBestuurders && inlichtingenEnInzage && verslag)

/-- Art. 2:49 lid 1 en 3: bij de grote vereniging in de zin van art. 2:360 lid 3: de laatste dag om de jaarrekening op te maken en ter
inzage te leggen (zes maanden, verlengbaar met maximaal vier maanden om bijzondere omstandigheden), en die voor de vergadering die haar
vaststelt ("uiterlijk een maand na afloop van de termijn", met de verlenging van de Algemene termijnenwet). -/
@[artikel "2:49" 1, artikel "2:49" 3]
def art2_49_termijnen (f : Ondernemingsfeiten) (eindeBoekjaar : Dag) (verlening : Nat)
    (bijzondereOmstandigheden : Bool) : Option (Dag × Dag) :=
  if art2_360_titel9 f .vereniging then
    let verlenging := if bijzondereOmstandigheden then min verlening 4 else 0
    let opmaak := maandenNaAfloop eindeBoekjaar (6 + verlenging)
    some (opmaak, uiterlijkNaAfloop opmaak 1)
  else none

/-- De jaarstukken van een grote vereniging. -/
@[artikel "2:49" 1, artikel "2:49" 2, artikel "2:49" 3]
structure Jaarstukkenvereniging where
  /-- De dag waarop de jaarrekening, en die waarop het bestuursverslag, voor de leden ter inzage lag op het kantoor. -/
  jaarrekeningTerInzage : Option Dag := none
  verslagTerInzage : Option Dag := none
  ondertekendDoorAllen : Bool := true
  /-- Van een ontbrekende handtekening is de reden vermeld. -/
  redenOntbrekendGemeld : Bool := false
  /-- De dag waarop de algemene vergadering de jaarrekening vaststelde. -/
  vastgesteld : Option Dag := none
  /-- Zij gebruikt art. 2:403. -/
  groepsvrijstelling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:49 lid 1–3: alles is op tijd gedaan. Het bestuursverslag hoeft niet als art. 2:396 lid 7 (kleine rechtspersoon) of 2:403 geldt. -/
@[artikel "2:49" 1, artikel "2:49" 2, artikel "2:49" 3]
def Jaarstukkenvereniging.opTijd (j : Jaarstukkenvereniging) (f : Ondernemingsfeiten) (g : Grootte)
    (eindeBoekjaar : Dag) (verlening : Nat)
    (bijzondereOmstandigheden : Bool) : Bool :=
  (art2_49_termijnen f eindeBoekjaar verlening bijzondereOmstandigheden).all fun (opmaak, vaststelling) =>
    let binnen (dag : Option Dag) (uiterlijk : Dag) := dag.any fun d => decide (eindeBoekjaar < d ∧ d ≤ uiterlijk)
    binnen j.jaarrekeningTerInzage opmaak &&
      (binnen j.verslagTerInzage opmaak || !bestuursverslagNodig g j.groepsvrijstelling) &&
      (j.ondertekendDoorAllen || j.redenOntbrekendGemeld) && binnen j.vastgesteld vaststelling

/-- Art. 2:49 lid 3: een bestuurder of commissaris heeft kwijting: "Vaststelling van de jaarrekening strekt niet tot kwijting", dus alleen
door een apart besluit. -/
@[artikel "2:49" 3]
def art2_49_kwijting (_jaarrekeningVastgesteld apartVerleend : Bool) : Bool := apartVerleend

-- Art. 2:49 lid 5: een tekort gaat alleen ten laste van wettelijke reserves voor zover de wet dat toestaat, net als bij art. 2:58 lid 4.
attribute [artikel "2:49" 5] tekortDelgbaar

/-- Art. 2:49 lid 6: ontheffing van opmaken, overleggen en vaststellen
vergt een verzoek en gewichtige redenen. -/
@[artikel "2:49" 6]
def art2_49_ontheffingMogelijk (verzocht gewichtigeRedenen : Bool) : Bool := verzocht && gewichtigeRedenen

/-- Of op het verzoek om ontheffing van de jaarrekening "Afdeling 4.1.3.3 van de Algemene wet bestuursrecht" van toepassing is, zodat
zwijgen van de minister een ontheffing geeft. Art. 2:49 lid 6, 2:58 lid 5 en 2:300 lid 5 zeggen dat, voor vereniging, coöperatie,
onderlinge en stichting; art. 2:101 lid 7 (nv) en 2:210 lid 8 (bv) niet. -/
@[artikel "2:49" 6, artikel "2:58" 5, artikel "2:300" 5, artikel "2:101" 7, artikel "2:210" 8]
def jaarrekeningontheffing_vanRechtswege (r : Rechtsvorm) (verzocht : Bool) : Bool :=
  verzocht && [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting].contains r

vereist AlgemeneWetBestuursrecht art "4:20b" voor art2_49_ontheffingMogelijk omdat
  "art. 2:49 lid 6: afdeling 4.1.3.3 over een positieve beschikking bij niet tijdig beslissen"

/-- Art. 2:50: bij de in art. 2:360 lid 3 bedoelde vereniging liggen de jaarrekening, het bestuursverslag en de gegevens van art. 2:392
lid 1 vanaf de oproep op kantoor, en leden kunnen er kosteloos een afschrift krijgen. `doenZichVoor`: de gegevens waarvoor aanleiding is.
Wat titel 9 niet vraagt, zoals een bestuursverslag van een kleine vereniging, hoeft er niet te liggen. -/
@[artikel "2:50"]
def art2_50_verstrekt (f : Ondernemingsfeiten) (g : Grootte)
    (groepsvrijstelling jaarrekeningVanafOproep verslagVanafOproep
    afschriftKosteloos : Bool) (doenZichVoor getoond : List OverigGegeven) : Bool :=
  !art2_360_titel9 f .vereniging || (jaarrekeningVanafOproep && afschriftKosteloos &&
    (verslagVanafOproep || !bestuursverslagNodig g groepsvrijstelling) &&
    overigeGegevensCompleet .vereniging g groepsvrijstelling doenZichVoor getoond)

/-- Zonder accountant of raad moet een kascommissie ten minste twee
niet-bestuurders hebben. **Een vereniging zonder buitenlandse vestiging hoeft er ook niets over te melden**; heeft zij er een, dan wel. De
regels over de winst hoeven er nooit bij. -/
theorem art2_48_tot_50_stukken :
    let groot : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    let a := OverigGegeven.accountantsverklaring
    art2_48_kascommissie false none 1 true true true = false ∧
    art2_48_kascommissie false none 2 true true true = true ∧
    art2_48_kascommissie false none 2 false true true = false ∧
    art2_49_ontheffingMogelijk true false = false ∧
    art2_50_verstrekt groot .groot false true true true [] [] = false ∧
    art2_50_verstrekt groot .groot false true true true [] [a] = true ∧
    art2_50_verstrekt groot .groot false true true true [.nevenvestigingen] [a] = false ∧
    art2_50_verstrekt groot .groot false true true true [.nevenvestigingen] [a, .nevenvestigingen] = true ∧
    art2_50_verstrekt groot .groot false true true true [.bijzondereZeggenschap] [a] = false ∧
    art2_50_verstrekt groot .groot false true true true [.winstbestemming] [a] = true ∧
    art2_50_verstrekt groot .groot false true true false [] [a] = false ∧
    art2_50_verstrekt groot .groot false true false true [] [a] = false ∧
    art2_50_verstrekt groot .groot false false true true [] [a] = false ∧
    art2_50_verstrekt groot .groot true true false true [] [] = true ∧
    art2_50_verstrekt groot .klein false true false true [] [] = true ∧
    art2_50_verstrekt {} .groot false false false false [] [] = true := by decide

/-- **Een kleine vereniging bespreekt haar cijfers binnen zes maanden, een grote volgt art. 2:49.** Loopt het boekjaar tot en met 30 juni,
dan mag de vergadering nog op 31 december. Vergaderen voordat het boekjaar om is, telt niet. Een dag na de termijn kan elk lid naar de
rechter. De langere verlenging van art. 2:49 is begrensd op vier maanden. -/
theorem art2_48_en_49_eindeBoekjaar :
    let eind := art2_10a_eindeBoekjaar 2025 none
    let juni := Datum.nr ⟨2025, 6, 30⟩
    let groot : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    art2_48_gewoneStukken {} eind (some (Datum.nr ⟨2026, 6, 30⟩)) none true true true = true ∧
    art2_48_gewoneStukken {} eind (some eind) none true true true = false ∧
    art2_48_gewoneStukken {} eind none none true true true = false ∧
    art2_48_gewoneStukken {} juni (some (Datum.nr ⟨2025, 12, 31⟩)) none true true true = true ∧
    art2_48_gewoneStukken {} juni (some (Datum.nr ⟨2026, 1, 1⟩)) none true true true = false ∧
    art2_48_gewoneStukken {} juni (some (Datum.nr ⟨2026, 1, 1⟩)) (some
      (Datum.nr ⟨2026, 2, 1⟩)) true true true = true ∧
    art2_48_uiterlijk eind (some (Datum.nr ⟨2026, 3, 1⟩)) = Datum.nr ⟨2026, 6, 30⟩ ∧
    art2_48_gewoneStukken {} eind (some (eind + 1)) none false true true = false ∧
    art2_48_gewoneStukken {} eind (some (eind + 1)) none true false true = false ∧
    art2_48_gewoneStukken {} eind (some (eind + 1)) none true true false = false ∧
    art2_48_gewoneStukken groot eind (some (Datum.nr ⟨2026, 9, 1⟩)) none true true true = true ∧
    art2_48_kanVorderen {} true false eind none (Datum.nr ⟨2026, 7, 1⟩) = true ∧
    art2_48_kanVorderen {} true false eind none (Datum.nr ⟨2026, 6, 30⟩) = false ∧
    art2_48_kanVorderen {} false false eind none (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_48_kanVorderen {} true true eind none (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_48_kanVorderen groot true false eind none (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    art2_48_omzetVoldaan { inHandelsregister := true } false = false ∧ art2_48_omzetVoldaan {} false = true ∧
    art2_49_termijnen groot juni 0 false = some (Datum.nr ⟨2025, 12, 31⟩, Datum.nr ⟨2026, 2, 2⟩) ∧
    art2_49_termijnen groot eind 5 true = some (Datum.nr ⟨2026, 10, 31⟩, Datum.nr ⟨2026, 11, 30⟩) ∧
    art2_49_termijnen {} eind 5 true = none := by decide +kernel

/-- **Een grote vereniging legt ook haar bestuursverslag op tijd ter inzage**, tenzij zij klein is in de zin van titel 9 of de
groepsvrijstelling gebruikt. Wie niet tekent, moet zeggen waarom. Goedkeuring van de cijfers is geen kwijting, en een wettelijke reserve
dekt geen tekort zonder dat de wet dat toestaat. -/
theorem art2_49_jaarstukken (t v w : Nat) :
    let eind := art2_10a_eindeBoekjaar 2025 none
    let groot : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    let juni := some (Datum.nr ⟨2026, 6, 30⟩)
    let j : Jaarstukkenvereniging :=
      { jaarrekeningTerInzage := juni, verslagTerInzage := juni, vastgesteld := some (Datum.nr ⟨2026, 7, 31⟩) }
    let goed (x : Jaarstukkenvereniging) (g : Grootte) := x.opTijd groot g eind 0 false
    (goed j .groot = true ∧ ({} : Jaarstukkenvereniging).opTijd {} .groot eind 0 false = true ∧
    goed { j with jaarrekeningTerInzage := some eind } .groot = false ∧ goed { j with jaarrekeningTerInzage := some (Datum.nr ⟨2026, 7, 1⟩) } .groot = false ∧
    goed { j with verslagTerInzage := none } .groot = false ∧ goed { j with verslagTerInzage := none } .klein = true ∧
    goed { j with verslagTerInzage := none, groepsvrijstelling := true } .groot = true ∧
    goed { j with ondertekendDoorAllen := false } .groot = false ∧
    goed { j with ondertekendDoorAllen := false, redenOntbrekendGemeld := true } .groot = true ∧
    goed { j with vastgesteld := some (Datum.nr ⟨2026, 8, 1⟩) } .groot = false ∧
    goed { j with vastgesteld := none } .groot = false) ∧
    art2_49_kwijting true false = false ∧ tekortDelgbaar t v w 0 = min t v := by
  exact ⟨by decide +kernel, rfl, (tekortDelgbaar_wettelijk t v w).1⟩

/-- Art. 2:51: de aankondiging van faillissement of surseance van een
ingeschreven vereniging wordt ook opgegeven aan het handelsregister. -/
@[artikel "2:51"]
def art2_51_registerOpgave (ingeschreven faillissementOfSurseance aankondigingStaatscourantVereist : Bool) : Bool :=
  ingeschreven && faillissementOfSurseance && aankondigingStaatscourantVereist

vereist Faillissementswet voor art2_51_registerOpgave omdat
  "art. 2:51: aankondigingen in de Staatscourant bij faillissement en surseance"

/-- Art. 2:52: een in deze titel toegelaten statutaire afwijking vereist
schriftelijke statuten. -/
@[artikel "2:52"]
def art2_52_magAfwijken (wetStaatAfwijkingToe schriftelijkeStatuten : Bool) : Bool :=
  art2_25_afwijkingToegestaan true wetStaatAfwijkingToe && schriftelijkeStatuten

/-- Alleen voor een ingeschreven vereniging komt naast de aankondiging in
de Staatscourant een opgave in het register. Een toegestane afwijking
krachtens ongeschreven statuten heeft geen effect. -/
theorem art2_51_en_52_vorm :
    art2_51_registerOpgave true true true = true ∧
    art2_51_registerOpgave false true true = false ∧
    art2_52_magAfwijken false true = false ∧ art2_52_magAfwijken true false = false ∧ art2_52_magAfwijken true true = true := by decide

end Wetgeving.BurgerlijkWetboek
