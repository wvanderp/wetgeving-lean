import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOprichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur

/-!
# Burgerlijk Wetboek Boek 2, titel 6: stichtingen (art. 2:285–2:304)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat een stichting is (art. 2:285 lid 1) en wat in haar statuten staat (art. 2:286 lid 4), staat in `Boek2/Rechtspersonen.lean`. Art. 2:291a is nog niet in werking (Stb. 2020, 507); de regel zegt dat zelf.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Geen leden, en geen geld naar binnen (art. 2:285 en 2:304) -/

/-- Wie bij een stichting betrokken is. -/
@[artikel "2:285" 2, artikel "2:304" 1]
inductive Stichtingsbetrokkene where
  /-- Hij mag volgens de statuten open plaatsen in organen vullen. -/
  | vultPlaatsenIn
  /-- Hij neemt deel aan een pensioenfonds of een ander fonds als bedoeld in art. 7:631 lid 3 onder c. -/
  | fondsdeelnemer
  /-- Hij heeft in wezen de positie van een lid. -/
  | alsLid
  deriving DecidableEq, Repr

/-- Art. 2:285 lid 1 en 2 en 2:304 lid 1: maakt zijn positie dat de stichting leden kent? -/
@[artikel "2:285" 2, artikel "2:304" 1]
def Stichtingsbetrokkene.isLid (b : Stichtingsbetrokkene) : Bool := b == .alsLid

/-- Een uitkering die een stichting volgens haar doel zou doen. -/
@[artikel "2:285" 3, artikel "2:304" 2]
inductive Doeluitkering where
  /-- Aan een oprichter of iemand uit een orgaan. `fondsaanspraak`: van een fonds als bedoeld in art. 2:304, uit een recht op pensioen of een aanspraak uit een arbeidsovereenkomst met een beding over zo'n fonds. -/
  | oprichterOfOrgaan (fondsaanspraak : Bool)
  /-- Aan een ander. -/
  | ander (ideeelOfSociaal : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:285 lid 3 en 2:304 lid 2: het doel mag deze uitkering inhouden. -/
@[artikel "2:285" 3, artikel "2:304" 2]
def Doeluitkering.toegestaan : Doeluitkering → Bool
  | .oprichterOfOrgaan f => f
  | .ander i => i

vereist Pensioenwet voor Doeluitkering.toegestaan omdat "art. 2:304: wat een pensioenfonds en een recht op pensioen is"

/-- **Een stichting is geen spaarpot voor haar oprichter.** Ook een uitkering met een sociaal doel mag niet naar hem toe; alleen zijn pensioen wel. Aan anderen geven mag alleen met een ideële of sociale strekking. -/
theorem art2_285_spaarpot : (Doeluitkering.oprichterOfOrgaan false).toegestaan = false ∧ (Doeluitkering.oprichterOfOrgaan true).toegestaan = true ∧ (Doeluitkering.ander true).toegestaan = true ∧ (Doeluitkering.ander false).toegestaan = false := by decide

/-- **Wie een bestuurder mag aanwijzen, is nog geen lid, en een deelnemer in een pensioenfonds ook niet.** Een organisatie met alleen zulke betrokkenen kan een stichting zijn; met echte leden niet. -/
theorem art2_285_leden (b : Stichtingsbetrokkene) : art2_285_stichting { voorbeeldStichting with heeftLeden := b.isLid } = decide (b ≠ .alsLid) := by cases b <;> decide

/-! ## De akte, de zetel en het register (art. 2:286–2:290) -/

/-- De akte waarin een stichting wordt opgericht. -/
@[artikel "2:286" 1, artikel "2:286" 2, artikel "2:286" 3, artikel "2:286" 4]
structure Stichtingsakte where
  notarieel : Bool := true
  taal : Aktetaal := .nederlands
  zetelInFryslan : Bool := false
  /-- Opgericht in een testament bij notariële akte; `some t`: de taal van de statuten daarin. -/
  testament : Option Aktetaal := none
  volmacht : Aktevolmacht := .nietNodig
  statuten : Statuten
  woordStichtingInNaam : Bool := true
  /-- Er komt een raad van commissarissen; `some b`: hun benoeming en ontslag zijn al dan niet geregeld. -/
  raadGeregeld : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:286 lid 2: Nederlands, of Fries bij een zetel in Fryslân. -/
@[artikel "2:286" 2]
def Aktetaal.kanStichting (t : Aktetaal) (zetelInFryslan : Bool) : Bool := t == .nederlands || (t == .fries && zetelInFryslan)

/-- Art. 2:286 lid 1–4: de akte voldoet. Een testament mag in een vreemde taal zijn, de statuten daarin niet. -/
@[artikel "2:286" 1, artikel "2:286" 2, artikel "2:286" 3, artikel "2:286" 4]
def Stichtingsakte.voldoet (a : Stichtingsakte) : Bool :=
  a.notarieel && (a.testament.getD a.taal).kanStichting a.zetelInFryslan && (a.volmacht == .nietNodig || a.volmacht == .schriftelijk) && art2_286_lid4_volledig a.statuten a.woordStichtingInNaam && a.raadGeregeld.getD true

/-- Art. 2:286 lid 5: wat de notaris persoonlijk vergoedt als de akte door zijn verzuim niet voldoet. -/
@[artikel "2:286" 5]
def Stichtingsakte.notarisVergoedt (a : Stichtingsakte) (schade : Nat) : Nat := if a.voldoet then 0 else schade

/-- Volledige statuten voor de voorbeelden hieronder. -/
def voorbeeldStatutenStichting : Statuten := { naam := some "Stichting Voorbeeld", zetel := some "Nissewaard", doel := some "hulp aan ouderen", benoemingEnOntslagBestuurders := true, bestemmingSaldo := true }

/-- **Je kunt in een Engels testament een stichting oprichten, als haar statuten maar Nederlands of Fries zijn.** Fries kan alleen met een zetel in Fryslân, zoals bij een vereniging. Vergeet de notaris het woord "stichting", dan betaalt hij de schade. -/
theorem art2_286_testament : let a : Stichtingsakte := { statuten := voorbeeldStatutenStichting }
    a.voldoet = true ∧ ({ a with taal := .engels } : Stichtingsakte).voldoet = false ∧ ({ a with taal := .engels, testament := some .nederlands } : Stichtingsakte).voldoet = true ∧ ({ a with testament := some .engels } : Stichtingsakte).voldoet = false ∧ ({ a with taal := .fries } : Stichtingsakte).voldoet = false ∧
    ({ a with taal := .fries, zetelInFryslan := true } : Stichtingsakte).voldoet = true ∧ ({ a with taal := .engels, zetelInFryslan := true } : Stichtingsakte).voldoet = false ∧ ({ a with notarieel := false } : Stichtingsakte).voldoet = false ∧ ({ a with volmacht := .mondeling } : Stichtingsakte).voldoet = false ∧
    ({ a with volmacht := .schriftelijk } : Stichtingsakte).voldoet = true ∧ ({ a with raadGeregeld := some false } : Stichtingsakte).voldoet = false ∧ ({ a with raadGeregeld := some true } : Stichtingsakte).voldoet = true ∧ ({ a with woordStichtingInNaam := false } : Stichtingsakte).notarisVergoedt 100 = 100 ∧ a.notarisVergoedt 100 = 0 ∧
    ({ a with statuten := { a.statuten with bestemmingSaldo := false } } : Stichtingsakte).voldoet = false := by decide

/-- Art. 2:287: de zetel: de gemeente uit de statuten, of anders die waar de notaris bij het passeren zijn standplaats had. -/
@[artikel "2:287"]
def art2_287_zetel (s : Statuten) (standplaatsNotaris : String) : String := s.zetel.getD standplaatsNotaris

/-- **Een stichting zonder zetel in haar statuten hoort bij haar notaris**, ook al eist art. 2:286 lid 4 dat de statuten er een noemen. De notaris die dat vergat, verstoot dus tegen de wet, maar de stichting is niet dakloos. -/
theorem art2_287_dakloos : let s : Statuten := { voorbeeldStatutenStichting with zetel := none }
    art2_287_zetel s "Utrecht" = "Utrecht" ∧ art2_286_lid4_volledig s true = false ∧ art2_287_zetel voorbeeldStatutenStichting "Utrecht" = "Nissewaard" := by decide

/-- Art. 2:289 lid 1 en 2: de bestuurder die de stichting verbindt, is naast haar hoofdelijk aansprakelijk zolang de inschrijving (met de gegevens van de oprichters) of de neerlegging van de akte met de statuten ontbreekt. -/
@[artikel "2:289" 1, artikel "2:289" 2]
def art2_289_bestuurderAansprakelijk (ingeschrevenMetOprichters akteNeergelegd bondStichting : Bool) : Bool := bondStichting && !(ingeschrevenMetOprichters && akteNeergelegd)

/-- **Alleen de bestuurder die zelf tekende, betaalt mee als de stichting nog niet in het register staat.** Zo ook bij de vereniging; bij een bv is elke bestuurder aansprakelijk (art. 2:180). -/
theorem art2_289_tekende (i n b : Bool) : art2_289_bestuurderAansprakelijk i n b = art2_29_aansprakelijk true i n b ∧ art2_289_bestuurderAansprakelijk false true true = true ∧ art2_289_bestuurderAansprakelijk true false true = true ∧ art2_289_bestuurderAansprakelijk true true true = false ∧
    art2_289_bestuurderAansprakelijk false false false = false ∧ art2_180_bestuurdersAansprakelijk true false false false = true := by cases i <;> cases n <;> cases b <;> decide

/-- Een uitkering door een stichting. -/
@[artikel "2:290" 1]
structure Stichtingsuitkering where
  /-- Aan wie, als nummer. -/
  aan : Nat
  bedrag : Nat
  datum : Dag
  deriving DecidableEq, Repr

/-- Art. 2:290 lid 1: de uitkeringen die in het eigen register van het bestuur horen: die van niet meer dan een kwart van wat in dat boekjaar kon worden uitgekeerd. -/
@[artikel "2:290" 1]
def art2_290_inRegister (uitkeerbaar : Nat) (us : List Stichtingsuitkering) : List Stichtingsuitkering := us.filter fun u => decide (4 * u.bedrag ≤ uitkeerbaar)

/-- Art. 2:290 lid 1 en 2: het bestuur houdt het register bij: elke uitkering die erin hoort, staat er met naam, adres, bedrag en datum in. -/
@[artikel "2:290" 1, artikel "2:290" 2]
def art2_290_bijgehouden (uitkeerbaar : Nat) (us ingeschreven : List Stichtingsuitkering) (metNaamEnAdres : Bool) : Bool := metNaamEnAdres && (art2_290_inRegister uitkeerbaar us).all ingeschreven.contains

vereist Handelsregisterwet2007 art "15a" lid 1 voor art2_290_inRegister omdat "art. 2:290 lid 1: wie meer dan een kwart krijgt, kan als uiteindelijk belanghebbende in het handelsregister horen"

/-- **Een stichting moet opschrijven wie een kleine gift kreeg, niet wie een grote kreeg.** Precies een kwart hoort er nog in, een cent meer niet. -/
theorem art2_290_kleineGift : let klein : Stichtingsuitkering := ⟨1, 25, 0⟩; let groot : Stichtingsuitkering := ⟨2, 26, 0⟩
    art2_290_inRegister 100 [klein, groot] = [klein] ∧ art2_290_bijgehouden 100 [klein, groot] [klein] true = true ∧ art2_290_bijgehouden 100 [klein, groot] [groot] true = false ∧ art2_290_bijgehouden 100 [klein, ⟨3, 10, 0⟩] [klein] true = false ∧ art2_290_bijgehouden 100 [klein] [klein] false = false := by decide

/-! ## Het bestuur (art. 2:291–2:292) -/

-- Art. 2:291 lid 1 en 2 geven het bestuur dezelfde bevoegdheid als art. 2:44 lid 1 en 2 bij de vereniging; lid 3–5 luiden als art. 2:44 lid 3–5.
attribute [artikel "2:291" 1, artikel "2:291" 2] art2_44_bestuursbevoegdheid
attribute [artikel "2:291" 3, artikel "2:292a" 2] richtsnoerGevolgd
attribute [artikel "2:291" 4, artikel "2:292a" 4] meervoudigStemrecht
attribute [artikel "2:291" 5, artikel "2:292a" 5] beletregeling

/-- Wie bij een stichting besluit als leden met een tegenstrijdig belang niet meedoen. -/
@[artikel "2:291" 6, artikel "2:292a" 7]
inductive StichtingsBeslisser where
  | bestuur | raadVanCommissarissen
  /-- Alle leden zijn betrokken en besluiten toch zelf, met hun overwegingen op papier. `orgaanBestuur`: het bestuur, anders de raad. -/
  | zelfMetVastlegging (orgaanBestuur : Bool)
  | volgensStatuten
  deriving DecidableEq, Repr

/-- Art. 2:291 lid 6 en 2:292a lid 7: wie besluit. Kan het orgaan "hierdoor" geen besluit nemen, dan gaat een bestuursbesluit naar de raad van
commissarissen. Is die er niet, of gaat het om een besluit van de raad, dan besluit het orgaan toch zelf, "onder schriftelijke vastlegging van de
overwegingen", tenzij de statuten anders bepalen. `minimum`: zoveel leden moeten volgens de statuten ten minste meedoen. Waren er zonder het
tegenstrijdige belang ook al te weinig, dan komt het niet "hierdoor" (zie `beslisserBijBelang`). -/
@[artikel "2:291" 6, artikel "2:292a" 7]
def stichtingsBeslisser (bestuursbesluit : Bool) (leden : List Orgaanlid) (raadAanwezig statutenAnders : Bool)
    (minimum : Nat := 1) : StichtingsBeslisser :=
  let nodig := max 1 minimum
  if nodig ≤ leden.length ∧ (leden.filter (·.doetMee)).length < nodig then
    if bestuursbesluit && raadAanwezig then .raadVanCommissarissen
    else if statutenAnders then .volgensStatuten else .zelfMetVastlegging bestuursbesluit
  else if bestuursbesluit then .bestuur else .raadVanCommissarissen

/-- **Moeten er volgens de statuten twee meebeslissen en houdt er één over, dan schrijft het bestuur van een stichting zonder raad op waarom het toch
besluit.** Een bestuur dat al te klein of leeg was, valt hier niet onder. -/
theorem art2_291_teWeinigOver (s : Bool) : stichtingsBeslisser true [⟨true⟩, ⟨false⟩] false false 2 = .zelfMetVastlegging true ∧
    stichtingsBeslisser true [⟨true⟩, ⟨false⟩] true s 2 = .raadVanCommissarissen ∧ stichtingsBeslisser true [⟨true⟩, ⟨false⟩, ⟨false⟩] true s 2 = .bestuur ∧
    stichtingsBeslisser true [⟨false⟩] true s 2 = .bestuur ∧ stichtingsBeslisser true [] true s = .bestuur ∧
    stichtingsBeslisser false [⟨true⟩, ⟨false⟩] true false 2 = .zelfMetVastlegging false := by cases s <;> decide

/-- **Bij een stichting mag een bestuur dat helemaal belang heeft bij een besluit, het toch zelf nemen**, als het opschrijft waarom. Bij een vereniging of nv gaat het naar de algemene vergadering; die heeft een stichting niet. -/
theorem art2_291_belang (r s : Bool) : stichtingsBeslisser true [⟨true⟩, ⟨true⟩] false false = .zelfMetVastlegging true ∧ beslisserBijBelang true [⟨true⟩, ⟨true⟩] false false = .algemeneVergadering ∧ stichtingsBeslisser true [⟨true⟩, ⟨false⟩] r s = .bestuur ∧ stichtingsBeslisser true [⟨true⟩] true s = .raadVanCommissarissen ∧
    stichtingsBeslisser true [⟨true⟩] false true = .volgensStatuten ∧ stichtingsBeslisser false [⟨true⟩] r false = .zelfMetVastlegging false ∧ stichtingsBeslisser false [⟨false⟩] r s = .raadVanCommissarissen ∧ stichtingsBeslisser false [⟨true⟩] r true = .volgensStatuten := by cases r <;> cases s <;> decide

/-- Art. 2:291 lid 7 en 2:292a lid 8: bestuurders of commissarissen krijgen een beloning: alleen als de statuten dat bepalen. -/
@[artikel "2:291" 7, artikel "2:292a" 8]
def art2_291_bezoldiging (statutenKennenToe : Bool) (bedrag : Nat) : Nat := if statutenKennenToe then bedrag else 0

/-- **Zwijgen de statuten, dan werkt een stichtingsbestuurder voor niets**; bij een vereniging kan de ledenvergadering hem dan juist wel betalen. En zonder grond in de statuten koopt een stichting geen huis en staat zij niet borg. -/
theorem art2_291_voorNiets (b : Nat) : art2_291_bezoldiging false b = 0 ∧ art2_291_bezoldiging true b = b ∧ (art2_44_adviesEnBezoldiging true false).2 = true ∧ art2_44_bestuursbevoegdheid true false true false = (false, false) ∧ art2_44_bestuursbevoegdheid false false true false = (true, true) ∧
    art2_44_bestuursbevoegdheid true true true false = (true, true) ∧ beletregeling false true = (false, true) ∧ meervoudigStemrecht 2 1 true = false := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- De dag waarop art. 2:291a in werking treedt; `none`: nog niet bepaald. -/
@[artikel "2:291a"]
def art2_291a_inwerking : Option Datum := none

/-- Art. 2:291a geldt op deze dag. -/
@[artikel "2:291a"]
def art2_291a_geldt (op : Datum) : Bool := art2_291a_inwerking.any (·.nr ≤ op.nr)

/-- Art. 2:291a lid 1 en 3 (nog niet in werking): de stichting kan de bestuurstaken op deze dag verdelen, met dezelfde eisen als de nv; bij de benoeming is gezegd wie uitvoerend is. -/
@[artikel "2:291a" 1, artikel "2:291a" 3]
def art2_291a_magVerdelen (op : Datum) (inStatuten : Bool) (uitvoerend nietUitvoerend : Nat) (natuurlijk soortVermeld : Bool) (tu tn : List Bestuurstaak) : Bool :=
  art2_291a_geldt op && soortVermeld && taakverdelingGeldig inStatuten uitvoerend nietUitvoerend natuurlijk tu tn

/-- Art. 2:291a lid 2, met dezelfde woorden als art. 2:44a lid 2: een bestuurder kan op deze dag alleen besluiten over een zaak die tot zijn taak hoort. -/
@[artikel "2:291a" 2]
def art2_291a_alleenBesluiten (op : Datum) (bijStatuten krachtensStatuten schriftelijk hoortBijTaak : Bool) : Bool :=
  art2_291a_geldt op && alleenBesluiten bijStatuten krachtensStatuten schriftelijk hoortBijTaak

/-- Art. 2:291a lid 4: het bestuur kan op deze dag een uitvoerende bestuurder schorsen. -/
@[artikel "2:291a" 4]
def art2_291a_kanSchorsen (op : Datum) (takenVerdeeld betrokkeneUitvoerend : Bool) : Bool := art2_291a_geldt op && bestuurKanSchorsen takenVerdeeld betrokkeneUitvoerend

-- Art. 2:291a lid 5 luidt als art. 2:44a lid 4, en gaat net als dat lid over de tijd dat het geldt.
attribute [artikel "2:291a" 5] art2_44a_lid4_besluitMee

/-- **Een stichting kan nog geen toezichthouders in haar bestuur zetten**, hoe de statuten ook luiden. Een aparte raad van commissarissen kan wel, want de uitzondering van art. 2:292a lid 1 kan zich nog niet voordoen.
Ook alleen besluiten en schorsen door het bestuur kunnen nog niet op art. 2:291a steunen. -/
theorem art2_291a_nogNiet (s n v : Bool) (u w : Nat) (tu tn : List Bestuurstaak) : art2_291a_magVerdelen peildatum s u w n v tu tn = false ∧ art2_140_raad true (art2_291a_magVerdelen peildatum s u w n v tu tn) true 1 = true ∧
    art2_291a_alleenBesluiten peildatum true s n true = false ∧ art2_291a_kanSchorsen peildatum true true = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 2:292 en 2:291 lid 2: is de stichting gebonden? De artikelen luiden als art. 2:45 en 2:44 lid 2 bij de vereniging. Het bestuur
vertegenwoordigt haar; een losse bestuurder alleen als de statuten hem die bevoegdheid geven. Voor een registergoed, borgtocht of zekerheid voor een
ander moet de bevoegdheid "uit de statuten" voortvloeien, ook voor het hele bestuur (`h`). -/
@[artikel "2:291" 2, artikel "2:292" 1, artikel "2:292" 2, artikel "2:292" 3, artikel "2:292" 4]
def Ondertekenaar.bindtStichting (o : Ondertekenaar) (statutenGevenBestuurder : Bool) (b : Tekenbeperking) (h : Handelingsbevoegdheid)
    (stichtingRoeptIn wederpartijWist : Bool) (gepubliceerd : Option Dag) (d : Dag) : Bool :=
  art2_45_vertegenwoordigt o statutenGevenBestuurder b h stichtingRoeptIn wederpartijWist gepubliceerd d

/-- **Eén bestuurder kan een stichting niet binden, een nv of bv wel**, tenzij de statuten het hem geven. Het hele bestuur kan het bij een gewone
handeling altijd, en een intern maximumbedrag helpt daar niet. Een huis koopt het alleen als de statuten dat toelaten. -/
theorem art2_292_eenBestuurder (d : Dag) : let huis : Handelingsbevoegdheid := { handeling := .registergoed }
    Ondertekenaar.bestuurder.bindtStichting false .geen {} false false none d = false ∧ Ondertekenaar.bestuurder.bindt .geen false false none d = true ∧
    Ondertekenaar.bestuurder.bindtStichting true .geen {} false false none d = true ∧ Ondertekenaar.helBestuur.bindtStichting false .geen {} true true none d = true ∧
    Ondertekenaar.bestuurder.bindtStichting true .bedragsgrens {} true true (some d) d = true ∧
    Ondertekenaar.helBestuur.bindtStichting false .bedragsgrens {} true true (some d) d = true ∧
    Ondertekenaar.bestuurder.bindtStichting true (.samenMetAnder false) {} true false (some d) d = false ∧
    Ondertekenaar.helBestuur.bindtStichting false .geen huis true false (some d) d = false ∧
    Ondertekenaar.helBestuur.bindtStichting false .geen huis false false (some d) d = true ∧
    Ondertekenaar.helBestuur.bindtStichting false .geen { huis with statutairToegekend := true } true false (some d) d = true ∧
    (Ondertekenaar.anderVolgensStatuten true).bindtStichting false .geen {} false false none d = true ∧
    (Ondertekenaar.anderVolgensStatuten false).bindtStichting true .geen {} false false none d = false := by
  simp [Ondertekenaar.bindtStichting, art2_45_vertegenwoordigt, Ondertekenaar.bindt, Handelingsbevoegdheid.vertegenwoordigen, Bestuurshandeling.bijzonder,
    art2_44_bestuursbevoegdheid, art2_6_tegenwerpelijk]

/-! ## De raad van commissarissen (art. 2:292a) -/

-- Art. 2:292a lid 1, 2 en 6 stellen dezelfde eisen aan raad en taak als art. 2:47 en 2:140; lid 10 en 11 luiden als art. 2:141.
attribute [artikel "2:292a" 1] art2_140_raad
attribute [artikel "2:292a" 2, artikel "2:292a" 6] Toezichttaak.vanRaad
attribute [artikel "2:292a" 10, artikel "2:292a" 11] art2_141_geinformeerd

/-- Art. 2:292a lid 3: de bestuurder is geschorst: door een raad die dat mag, en niet opgeheven door degene die hem kan benoemen, als nummer. -/
@[artikel "2:292a" 3]
def art2_292a_lid3_geschorst (raadBestaat statutenAnders : Bool) (benoemer : Nat) (opgehevenDoor : Option Nat) : Bool := art2_147_magSchorsen raadBestaat statutenAnders && opgehevenDoor != some benoemer

/-- Art. 2:292a lid 9: de voordracht of aanbeveling is volledig: dezelfde gegevens als bij een vereniging (art. 2:47a lid 2), dus zonder aandelenbezit. -/
@[artikel "2:292a" 9]
def art2_292a_lid9_volledig (gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool := art2_47a_voordracht gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen

/-- **De raad van toezicht kan de directeur schorsen, en alleen wie hem benoemt, kan dat terugdraaien.** Benoemt de raad zelf, dan is er dus niemand anders. Een bv kan geen toezichthouder zijn. -/
theorem art2_292a_schorsen : art2_292a_lid3_geschorst (art2_140_raad true false true 3) false 7 none = true ∧ art2_292a_lid3_geschorst (art2_140_raad true false true 3) false 7 (some 7) = false ∧ art2_292a_lid3_geschorst (art2_140_raad true false true 3) false 7 (some 8) = true ∧ art2_292a_lid3_geschorst (art2_140_raad true false false 3) false 7 none = false ∧
    art2_292a_lid3_geschorst true true 7 none = false ∧ art2_292a_lid9_volledig true false false false = false ∧ art2_292a_lid9_volledig true true true false = false ∧ art2_292a_lid9_volledig true true false false = true ∧ art2_292a_lid9_volledig false true false false = false ∧ art2_142_lid3_volledig { aandelenbedrag := false } [] true false false = false := by decide

/-! ## De statuten wijzigen (art. 2:293–2:296) -/

/-- Art. 2:293: de wijziging door een orgaan van de stichting geldt: de statuten laten haar toe en zij staat in een notariële akte. De neerlegging bij het handelsregister is een plicht van de bestuurders daarna. Uitkomst: (geldig, plichten vervuld). -/
@[artikel "2:293"]
def art2_293_wijziging (statutenLatenToe notarieel neergelegd : Bool) : Bool × Bool := (statutenLatenToe && notarieel, neergelegd)

/-- Wie de rechtbank iets over een stichting vraagt. -/
@[artikel "2:294" 1, artikel "2:295", artikel "2:297" 2, artikel "2:298" 1, artikel "2:299", artikel "2:301" 1]
inductive Stichtingsverzoeker where
  | oprichter | bestuur | openbaarMinisterie | stichting | belanghebbende
  /-- Iemand zonder eigen belang. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Waarom de rechtbank de statuten wijzigt. -/
@[artikel "2:294" 1, artikel "2:294" 3]
inductive Wijzigingsnood where
  /-- Lid 1: ongewijzigd leiden de statuten tot gevolgen die bij de oprichting redelijkerwijs niet zijn gewild, en wijzigen kan niet of wie het kan, doet het niet. -/
  | ongewildeGevolgen (nietGewild kanOfWilNiemand : Bool)
  /-- Lid 3: om ontbinding te voorkomen op grond van art. 2:21, of omdat het vermogen te klein is (art. 2:301 lid 1 onder a). -/
  | ontbindingDreigt
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:294 lid 1 en 3 en 2:296: de rechtbank kan de statuten wijzigen: op verzoek van een oprichter, het bestuur of het openbaar ministerie, of ambtshalve (`none`) in een geding over ontbinding op grond van art. 2:21 of 2:301 lid 1 onder a. -/
@[artikel "2:294" 1, artikel "2:294" 3, artikel "2:296"]
def Wijzigingsnood.rechterKanWijzigen (w : Wijzigingsnood) (v : Option Stichtingsverzoeker) (inOntbindingsgeding : Bool) : Bool :=
  v.elim inOntbindingsgeding (fun v => v == .oprichter || v == .bestuur || v == .openbaarMinisterie) && match w with
    | .ongewildeGevolgen g n => g && n
    | .ontbindingDreigt => true
    | .anders => false

/-- Art. 2:294 lid 2: de wijziging blijft binnen wat de rechter mag: niet meer dan nodig, en een nieuw doel alleen als dat nodig is en verwant aan het oude. Hij mag anders wijzigen dan is gevraagd. `doel`: `some (nodig, verwant)` als het doel verandert. -/
@[artikel "2:294" 2]
def art2_294_lid2_binnenGrenzen (nietMeerDanNodig : Bool) (doel : Option (Bool × Bool)) : Bool := nietMeerDanNodig && doel.all fun (nodig, verwant) => nodig && verwant

/-- **Een stichting tegen een ziekte die is uitgeroeid, kan van de rechter een nieuw doel krijgen, als het maar lijkt op het oude.** De oprichter kan dat vragen, een boze donateur niet. Zelf wijzigen kan alleen als de statuten dat toelaten. -/
theorem art2_294_ziekte (b : Bool) : let w := Wijzigingsnood.ongewildeGevolgen true true
    w.rechterKanWijzigen (some .oprichter) b = true ∧ w.rechterKanWijzigen (some .bestuur) b = true ∧ w.rechterKanWijzigen (some .openbaarMinisterie) b = true ∧ w.rechterKanWijzigen (some .belanghebbende) b = false ∧ w.rechterKanWijzigen (some .stichting) b = false ∧ w.rechterKanWijzigen none b = b ∧
    (Wijzigingsnood.ongewildeGevolgen true false).rechterKanWijzigen (some .bestuur) b = false ∧ (Wijzigingsnood.ongewildeGevolgen false true).rechterKanWijzigen (some .bestuur) b = false ∧ Wijzigingsnood.ontbindingDreigt.rechterKanWijzigen (some .bestuur) b = true ∧ Wijzigingsnood.anders.rechterKanWijzigen (some .bestuur) b = false ∧
    art2_294_lid2_binnenGrenzen true (some (true, true)) = true ∧ art2_294_lid2_binnenGrenzen true (some (true, false)) = false ∧ art2_294_lid2_binnenGrenzen true (some (false, true)) = false ∧ art2_294_lid2_binnenGrenzen false none = false ∧ art2_294_lid2_binnenGrenzen true none = true ∧
    art2_293_wijziging false true b = (false, b) ∧ art2_293_wijziging true false b = (false, b) ∧ art2_293_wijziging true true b = (true, b) := by cases b <;> decide

/-- Art. 2:295 en 2:296: de rechtbank kan een statutenwijziging vernietigen: zij maakt dat de stichting kan worden ontbonden en leidt niet tot omzetting. Op verzoek van de stichting, een belanghebbende of het openbaar ministerie, of ambtshalve (`none`) in een ontbindingsgeding.
Een termijn is er niet ("te allen tijde"): art. 2:295 noemt van art. 2:15 alleen lid 3 en 4. -/
@[artikel "2:295", artikel "2:296"]
def art2_295_vernietigbaar (maaktOntbindingMogelijk leidtTotOmzetting : Bool) (v : Option Stichtingsverzoeker) (inOntbindingsgeding : Bool) : Bool :=
  maaktOntbindingMogelijk && !leidtTotOmzetting && v.elim inOntbindingsgeding fun v => v == .stichting || v == .belanghebbende || v == .openbaarMinisterie

/-- **Verandert het bestuur het doel in "geld verdienen voor ons", dan kan de rechter dat ook na tien jaar nog terugdraaien.** Een gewoon gebrekkig besluit staat na een jaar vast (art. 2:15 lid 5). -/
theorem art2_295_naTienJaar (b : Bool) : let d := Datum.nr ⟨2016, 3, 1⟩
    art2_295_vernietigbaar true false (some .belanghebbende) b = true ∧ ((VernietigingsvorderingBesluit.belanghebbende true true).uitslag { totstandkomingsgebrek := true } true (some d) none none (Datum.nr ⟨2026, 3, 1⟩)).1 = false ∧ art2_295_vernietigbaar true true (some .belanghebbende) b = false ∧
    art2_295_vernietigbaar false false (some .stichting) b = false ∧ art2_295_vernietigbaar true false (some .stichting) b = true ∧ art2_295_vernietigbaar true false (some .openbaarMinisterie) b = true ∧ art2_295_vernietigbaar true false (some .buitenstaander) b = false ∧ art2_295_vernietigbaar true false (some .oprichter) b = false ∧
    art2_295_vernietigbaar true false none b = b := by cases b <;> decide +kernel

/-! ## Toezicht door het openbaar ministerie, en ontslag (art. 2:297–2:299) -/

/-- Art. 2:297 lid 1: het openbaar ministerie mag het bestuur om inlichtingen vragen. -/
@[artikel "2:297" 1]
def art2_297_magVragen (ernstigeTwijfelNaleving twijfelGoedBestuur : Bool) : Bool := ernstigeTwijfelNaleving || twijfelGoedBestuur

/-- Art. 2:297 lid 2: de voorzieningenrechter kan de stichting bevelen haar boeken en waarden te tonen, als het bestuur niet behoorlijk antwoordde. Uitkomst: (bevel mogelijk, hoger beroep of cassatie mogelijk). -/
@[artikel "2:297" 2]
def art2_297_bevel (magVragen verzocht behoorlijkVoldaan : Bool) : Bool × Bool := (magVragen && verzocht && !behoorlijkVoldaan, false)

/-- Waarom de rechtbank een bestuurder of commissaris van een stichting ontslaat (art. 2:298 lid 1). -/
@[artikel "2:298" 1]
inductive OntslaggrondStichting where
  | verwaarlozing | gewichtigeRedenen | ingrijpendGewijzigdeOmstandigheden
  /-- Een bevel van art. 2:297 niet (behoorlijk) opgevolgd. -/
  | bevelGenegeerd (bevel : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:298 lid 1, 2 en 4: (de rechtbank kan hem ontslaan, zij kan hem hangende het onderzoek schorsen). Voor commissarissen geldt hetzelfde. -/
@[artikel "2:298" 1, artikel "2:298" 2, artikel "2:298" 4]
def OntslaggrondStichting.ontslag (g : OntslaggrondStichting) (v : Stichtingsverzoeker) (onderzoekLoopt : Bool) : Bool × Bool :=
  let ontvankelijk := v == .belanghebbende || v == .openbaarMinisterie
  (ontvankelijk && match g with | .bevelGenegeerd b => b | .anders => false | _ => true, ontvankelijk && onderzoekLoopt)

/-- Art. 2:298 lid 3 en 4: hij kan op deze dag geen bestuurder of commissaris van een stichting worden: vijf jaar na zijn ontslag door de rechtbank, tenzij hem geen ernstig verwijt treft. -/
@[artikel "2:298" 3, artikel "2:298" 4]
def art2_298_lid3_uitgesloten (ontslagen : Dag) (geenErnstigVerwijt : Bool) (op : Dag) : Bool := !geenErnstigVerwijt && decide (ontslagen ≤ op ∧ op ≤ Kalender.jarenLater ontslagen 5)

-- Art. 2:298a: herstel van de arbeidsovereenkomst kan niet, zoals art. 2:134 lid 3 voor de nv zegt; ook niet bij commissarissen.
attribute [artikel "2:298a" 1, artikel "2:298a" 2] herstelArbeidsovereenkomstMogelijk

/-- **Wie de officier van justitie zijn boeken niet laat zien, kan zijn stichting kwijtraken, en vijf jaar lang elke andere stichting ook.** Een bv besturen mag hij nog wel. Tegen het bevel tot inzage is geen beroep mogelijk. -/
theorem art2_298_boeken : let d := Datum.nr ⟨2026, 9, 1⟩; let bevel := (art2_297_bevel (art2_297_magVragen true false) true false).1
    bevel = true ∧ (art2_297_bevel true true true).1 = false ∧ (art2_297_bevel true false false).1 = false ∧ (art2_297_bevel false true false) = (false, false) ∧ art2_297_magVragen false true = true ∧ art2_297_magVragen false false = false ∧ (OntslaggrondStichting.bevelGenegeerd bevel).ontslag .openbaarMinisterie true = (true, true) ∧
    (OntslaggrondStichting.bevelGenegeerd false).ontslag .openbaarMinisterie false = (false, false) ∧ OntslaggrondStichting.verwaarlozing.ontslag .buitenstaander true = (false, false) ∧ OntslaggrondStichting.verwaarlozing.ontslag .belanghebbende false = (true, false) ∧ OntslaggrondStichting.anders.ontslag .belanghebbende true = (false, true) ∧
    art2_298_lid3_uitgesloten d false (Datum.nr ⟨2031, 9, 1⟩) = true ∧ art2_298_lid3_uitgesloten d false (Datum.nr ⟨2031, 9, 2⟩) = false ∧ art2_298_lid3_uitgesloten d true d = false ∧ art2_298_lid3_uitgesloten d false d = true ∧ art2_298_lid3_uitgesloten d false (d - 1) = false ∧ herstelArbeidsovereenkomstMogelijk true = false := by decide +kernel

/-- Art. 2:299: de rechtbank kan een open plaats in het bestuur vullen: het voorgeschreven bestuur ontbreekt (deels), de statuten lossen het niet op, en een belanghebbende of het openbaar ministerie vraagt het. Uitkomst: hoeveel plaatsen. -/
@[artikel "2:299"]
def art2_299_teVullen (voorgeschreven aanwezig volgensStatutenGevuld : Nat) (v : Stichtingsverzoeker) : Nat := if v == .belanghebbende || v == .openbaarMinisterie then voorgeschreven - aanwezig - volgensStatutenGevuld else 0

/-- **Een stichting waarvan het hele bestuur is weggelopen, krijgt van de rechter een nieuw bestuur.** Zijn er genoeg mensen, dan doet hij niets. -/
theorem art2_299_weggelopen : art2_299_teVullen 3 0 0 .belanghebbende = 3 ∧ art2_299_teVullen 3 1 1 .openbaarMinisterie = 1 ∧ art2_299_teVullen 3 3 0 .belanghebbende = 0 ∧ art2_299_teVullen 3 0 0 .buitenstaander = 0 := by decide

/-! ## Te veel functies (art. 2:297a en 2:297b) -/

/-- Art. 2:297a lid 1: de grenzen aan het aantal functies gelden voor deze stichting: zij moet volgens de wet een verantwoording maken die (gelijkwaardig aan) een jaarrekening is, en zij is twee jaar achter elkaar groot. In `Jaarcijfers` staan bij haar de totale baten in plaats van de omzet. -/
@[artikel "2:297a" 1]
def art2_297a_vanToepassing (wettelijkeVerantwoording : Bool) (jaren : List Jaarcijfers) : Bool := wettelijkeVerantwoording && grootVoorLimiet jaren

/-- Art. 2:297a lid 2 en 3: hij kan bestuurder van deze stichting worden: hooguit twee toezichtfuncties bij grote rechtspersonen en geen voorzitterschap, zoals bij een nv of bv. -/
@[artikel "2:297a" 2, artikel "2:297a" 3]
def art2_297a_kanBestuurder (wettelijkeVerantwoording : Bool) (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !art2_297a_vanToepassing wettelijkeVerantwoording jaren || art2_132a_kanBestuurder jaren fs

/-- Art. 2:297b lid 1 en 2: hij kan toezichthouder bij deze stichting worden: minder dan vijf andere functies, met een voorzitterschap als twee. -/
@[artikel "2:297b" 1, artikel "2:297b" 2]
def art2_297b_kanToezichthouder (wettelijkeVerantwoording : Bool) (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool := !art2_297a_vanToepassing wettelijkeVerantwoording jaren || art2_142a_kanCommissaris jaren fs

/-- Art. 2:297a lid 3 onder d en 2:297b lid 2: hij kan bij deze stichting worden aangesteld. Een tijdelijke aanstelling
door de ondernemingskamer "geldt … niet als benoeming"; daarvoor geldt geen grens. -/
@[artikel "2:297a" 3, artikel "2:297b" 2]
def art2_297a_en_297b_kanKrijgen (toezichthouder tijdelijkDoorOndernemingskamer wettelijkeVerantwoording : Bool)
    (jaren : List Jaarcijfers) (fs : List Toezichtfunctie) : Bool :=
  tijdelijkDoorOndernemingskamer || if toezichthouder then art2_297b_kanToezichthouder wettelijkeVerantwoording jaren fs
    else art2_297a_kanBestuurder wettelijkeVerantwoording jaren fs

attribute [artikel "2:297a" 4, artikel "2:297b" 3] besluitMetNietigBenoemde

/-- **Stuurt de ondernemingskamer tijdelijk een bestuurder naar een groot ziekenhuis, dan tellen zijn commissariaten
niet.** -/
theorem art2_297a_tijdelijk (v : Bool) : let g : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let f : Toezichtfunctie := {}
    art2_297a_en_297b_kanKrijgen false true v [g, g] [f, f, f] = true ∧
    art2_297a_en_297b_kanKrijgen false false true [g, g] [f, f, f] = false ∧
    art2_297a_en_297b_kanKrijgen true false true [g, g] [f, f, f] = true ∧
    art2_297a_en_297b_kanKrijgen true false true [g, g] [f, f, f, f, f] = false ∧
    art2_297a_en_297b_kanKrijgen true true v [g, g] [f, f, f, f, f] = true := by cases v <;> decide

/-- **De directeur van een groot ziekenhuis in stichtingsvorm mag niet ook drie bedrijven controleren.** Een grote stichting zonder wettelijke verantwoordingsplicht is vrij, en een functie daar telt ook elders niet mee. -/
theorem art2_297a_ziekenhuis : let g : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let f : Toezichtfunctie := {}; let bij (verplicht : Bool) : Toezichtfunctie := { bijGroteRechtspersoon := art2_297a_vanToepassing verplicht [g, g] }
    art2_297a_kanBestuurder true [g, g] [f, f, f] = false ∧ art2_297a_kanBestuurder true [g, g] [f, f] = true ∧ art2_297a_kanBestuurder true [g, g] [{ f with voorzitter := true }] = false ∧ art2_297a_kanBestuurder false [g, g] [f, f, f] = true ∧ art2_297a_kanBestuurder true [g] [f, f, f] = true ∧
    art2_297b_kanToezichthouder true [g, g] [f, f, f, f] = true ∧ art2_297b_kanToezichthouder true [g, g] [f, f, f, f, f] = false ∧ art2_297b_kanToezichthouder true [g, g] [f, f, f, { f with voorzitter := true }] = false ∧ art2_297b_kanToezichthouder false [g, g] [f, f, f, f, f] = true ∧
    art2_132a_kanBestuurder [g, g] [f, f, bij true] = false ∧ art2_132a_kanBestuurder [g, g] [f, f, bij false] = true ∧ besluitMetNietigBenoemde true {} = .geldig := by decide

/-! ## Cijfers (art. 2:299a en 2:300) -/

/-- Art. 2:299a: de staat van baten en lasten noemt de netto-omzet van de ondernemingen die in het handelsregister moeten staan. -/
@[artikel "2:299a"]
def art2_299a_voldaan (f : Ondernemingsfeiten) (omzetVermeld : Bool) : Bool := !f.inHandelsregister || omzetVermeld

/-- Art. 2:300 lid 1 en 3: de laatste dag om de jaarrekening op te maken (zes maanden, met hooguit vier maanden uitstel) en om haar vast te stellen (een maand later); `none`: titel 9 geldt niet voor deze stichting. -/
@[artikel "2:300" 1, artikel "2:300" 3]
def art2_300_termijnen (f : Ondernemingsfeiten) (eindeBoekjaar : Dag) (verlening : Nat) (bijzondereOmstandigheden : Bool) : Option (Dag × Dag) :=
  if art2_360_titel9 f .stichting then let o := opmaakUiterlijk eindeBoekjaar 6 4 verlening bijzondereOmstandigheden; some (o, uiterlijkNaAfloop o 1) else none

/-- Wie de jaarrekening van een stichting vaststelt. -/
@[artikel "2:300" 3]
inductive VaststellerStichting where
  | orgaanVolgensStatuten | toezichthoudendOrgaan | bestuur
  deriving DecidableEq, Repr

/-- Art. 2:300 lid 3: het orgaan uit de statuten, anders de toezichthouder, en anders het bestuur zelf. -/
@[artikel "2:300" 3]
def art2_300_vaststeller (inStatuten toezichthouder : Bool) : VaststellerStichting := if inStatuten then .orgaanVolgensStatuten else if toezichthouder then .toezichthoudendOrgaan else .bestuur

/-- Art. 2:300 lid 1 en 2: de stukken voldoen: ter inzage met gratis afschrift voor de leden van het vaststellende orgaan, getekend door bestuur en toezichthouders of met de reden, met bestuursverslag (niet bij een kleine stichting of met de groepsvrijstelling) en met de overige gegevens
van art. 2:392 waarvoor aanleiding is (`doenZichVoor`). -/
@[artikel "2:300" 1, artikel "2:300" 2]
def art2_300_stukken (g : Grootte) (terInzageMetAfschrift ondertekendOfReden bestuursverslag groepsvrijstelling : Bool) (doenZichVoor gegevens : List OverigGegeven) : Bool :=
  terInzageMetAfschrift && ondertekendOfReden && (bestuursverslag || !bestuursverslagNodig g groepsvrijstelling) &&
    overigeGegevensCompleet .stichting g groepsvrijstelling doenZichVoor gegevens

attribute [artikel "2:300" 4] tekortDelgbaar
attribute [artikel "2:300" 5] art2_49_ontheffingMogelijk

/-- **Een stichting zonder toezicht keurt haar eigen cijfers goed.** Een grote stichting met een bedrijf heeft daarvoor dezelfde tijd als een grote vereniging. -/
theorem art2_300_eigenCijfers (v : Nat) (b : Bool) : let e := art2_10a_eindeBoekjaar 2025 none; let f : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    art2_300_vaststeller false false = .bestuur ∧ art2_300_vaststeller false true = .toezichthoudendOrgaan ∧ art2_300_vaststeller true b = .orgaanVolgensStatuten ∧ art2_300_termijnen f e v b = art2_49_termijnen f e v b ∧ art2_300_termijnen f e 9 true = some (Datum.nr ⟨2026, 10, 31⟩, Datum.nr ⟨2026, 11, 30⟩) ∧
    art2_300_termijnen f e 9 false = some (Datum.nr ⟨2026, 6, 30⟩, Datum.nr ⟨2026, 7, 31⟩) ∧ art2_300_termijnen {} e v b = none ∧ art2_299a_voldaan f false = false ∧ art2_299a_voldaan f true = true ∧ art2_299a_voldaan {} false = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl⟩

/-- **Een boekjaar tot en met 30 juni 2025 geeft tijd tot en met de laatste dag van de maand, bij elke rechtsvorm.** Zes maanden eindigen op 31 december (jaarvergadering, eigen aandelen kopen, vereniging, stichting en
coöperatie; de maand daarna voor de vaststelling eindigt op maandag 2 februari), vijf op 30 november (jaarrekening van een nv of bv) en tien maanden na 28 februari op 31 december (verslag aan de SER). -/
theorem naAfloopBoekjaar_maandeinde : let e := Datum.nr ⟨2025, 6, 30⟩; let f : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    let o := Datum.nr ⟨2025, 12, 31⟩; let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let z : Zetelbeleid := { streefcijfers := [.bestuur, .raadVanCommissarissen, .leidinggevenden] }
    art2_108_uiterlijk e none = o ∧ art2_300_termijnen f e 0 false = some (o, Datum.nr ⟨2026, 2, 2⟩) ∧ art2_49_termijnen f e 0 false = some (o, Datum.nr ⟨2026, 2, 2⟩) ∧ art2_58_termijnen e 0 false = (o, Datum.nr ⟨2026, 2, 2⟩) ∧
    art2_101_opmaakUiterlijk e .geen false 0 false = Datum.nr ⟨2025, 11, 30⟩ ∧ art2_101_opmaakUiterlijk (Datum.nr ⟨2025, 2, 28⟩) .geen false 0 false = Datum.nr ⟨2025, 7, 31⟩ ∧
    Toetsbalans.laatToe { stand := ⟨600, 500, 0⟩, nietVastgesteld := [e] } 1 o = true ∧ Toetsbalans.laatToe { stand := ⟨600, 500, 0⟩, nietVastgesteld := [e] } 1 (o + 1) = false ∧
    ({ z with verslagAanSer := some (Datum.nr ⟨2025, 12, 31⟩) } : Zetelbeleid).voldoet [groot, groot] false (Datum.nr ⟨2025, 2, 28⟩) = true := by decide +kernel

/-- **Een grote stichting hoort een accountantsverklaring bij haar cijfers te leggen, maar hoeft niets over winst te zeggen.** Uit een wettelijke reserve mag zij een tekort alleen dekken voor zover de wet dat toestaat. -/
theorem art2_300_verklaring (t w : Nat) : let g : List OverigGegeven := [.accountantsverklaring, .bijzondereZeggenschap, .nevenvestigingen]
    art2_300_stukken .groot true true true false g.tail g = true ∧ art2_300_stukken .groot true true true false [] [.accountantsverklaring] = true ∧ art2_300_stukken .groot true true true false [.nevenvestigingen] [.accountantsverklaring] = false ∧ art2_300_stukken .groot true true true false g.tail g.tail = false ∧
    art2_300_stukken .groot true true false false [] g = false ∧ art2_300_stukken .groot true true false true [] [] = true ∧ art2_300_stukken .klein true true false false [] [] = true ∧
    art2_300_stukken .klein false true true false [] [] = false ∧ art2_300_stukken .klein true false true false [] [] = false ∧ tekortDelgbaar t 0 w 0 = 0 ∧ art2_49_ontheffingMogelijk true false = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by simp [tekortDelgbaar], rfl⟩

/-! ## Aansprakelijkheid (art. 2:300a) -/

/-- Wat een stichting meebrengt voor de aansprakelijkheid van haar bestuur (art. 2:300a lid 2). -/
@[artikel "2:300a" 2]
structure Stichtingsprofiel where
  /-- a: zij is onderworpen aan de heffing van vennootschapsbelasting. -/
  vennootschapsbelasting : Bool := false
  /-- b: zij moet volgens de wet een (aan een jaarrekening gelijkwaardige) verantwoording opstellen. -/
  wettelijkeVerantwoording : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:300a lid 2: art. 2:138 lid 2 en 2:139 gelden ook. -/
@[artikel "2:300a" 2]
def Stichtingsprofiel.strenger (p : Stichtingsprofiel) : Bool := p.vennootschapsbelasting || p.wettelijkeVerantwoording

/-- Art. 2:300a lid 1–3: het bestuur (of de raad, voor zijn toezicht) is in het faillissement aansprakelijk voor het
tekort. Zonder de voorwaarden van lid 2 is er geen vermoeden bij een verzuim: de curator moet onbehoorlijk bestuur in de
laatste drie jaar (art. 2:138 lid 6) en de oorzaak zelf aantonen. -/
@[artikel "2:300a" 1, artikel "2:300a" 2, artikel "2:300a" 3]
def Bestuursbeleid.aansprakelijkStichting (b : Bestuursbeleid) (p : Stichtingsprofiel) : Bool := if p.strenger then b.aansprakelijk else b.kennelijkInPeriode && b.belangrijkeOorzaak.getD false

/-- Art. 2:300a lid 2 en 3: deze bestuurder of commissaris staat tegenover derden in voor misleidende cijfers. -/
@[artikel "2:300a" 2, artikel "2:300a" 3]
def Misleidendstuk.aansprakelijkStichting (m : Misleidendstuk) (p : Stichtingsprofiel) (commissaris bewijstNietTeWijten : Bool) : Bool := p.strenger && m.aansprakelijk commissaris bewijstNietTeWijten

-- Art. 2:300a lid 1 en 3: art. 2:131 en 2:138 lid 1 en 3–10 gelden ook voor bestuurders van een stichting, en art. 2:9 voor haar commissarissen.
attribute [artikel "2:300a" 1] Bestuurderszaak.bijRechtbank Aangesprokene.meeAansprakelijk art2_138_bedrag art2_138_binnenDrieJaar Wegmaking.vernietigdVoor Wegmaking.vernietigdTegenDerde art2_138_lid10_verzoek Bestuurderszaak.bevoegdeRechter
attribute [artikel "2:300a" 3] art2_9_aansprakelijk

/-- **De penningmeester van de buurtstichting die geen cijfers publiceerde, hoeft bij een faillissement niets te bewijzen; die van een stichting met een belast bedrijf wel.** Wie echt wanbestuur pleegde, is bij beide aansprakelijk. -/
theorem art2_300a_penningmeester (b : Bestuursbeleid) (hk : b.kennelijkOnbehoorlijk = none) (hv : b.verzuim = true) (hn : b.belangrijkeOorzaak = none) : b.aansprakelijkStichting {} = false ∧
    b.aansprakelijkStichting { vennootschapsbelasting := true } = true ∧
    b.aansprakelijkStichting { wettelijkeVerantwoording := true } = true := by
  simp [Bestuursbeleid.aansprakelijkStichting, Stichtingsprofiel.strenger, Bestuursbeleid.aansprakelijk, Bestuursbeleid.kennelijkInPeriode, hk, hv, hn]

/-- Kennelijk wanbestuur dat het faillissement veroorzaakte, telt bij elke stichting. Misleidende cijfers brengen alleen het bestuur van een stichting als bedoeld in lid 2 in de problemen, en haar commissarissen alleen bij de jaarrekening. -/
theorem art2_300a_wanbestuur (v b : Bool) : let f := Datum.nr ⟨2026, 9, 1⟩; let oud := Datum.nr ⟨2023, 8, 31⟩
    Bestuursbeleid.aansprakelijkStichting { failliet := f, kennelijkOnbehoorlijk := some (f - 1), belangrijkeOorzaak := some true } ⟨v, b⟩ = true ∧
    Bestuursbeleid.aansprakelijkStichting { failliet := f, kennelijkOnbehoorlijk := some (f - 1) } ⟨v, b⟩ = false ∧
    Bestuursbeleid.aansprakelijkStichting { failliet := f, kennelijkOnbehoorlijk := some oud, belangrijkeOorzaak := some true } ⟨v, b⟩ = false ∧
    Misleidendstuk.jaarrekening.aansprakelijkStichting {} false false = false ∧
    Misleidendstuk.jaarrekening.aansprakelijkStichting ⟨true, b⟩ false false = true ∧ Misleidendstuk.bestuursverslag.aansprakelijkStichting ⟨true, b⟩ true false = false ∧ Misleidendstuk.jaarrekening.aansprakelijkStichting ⟨v, true⟩ true false = true ∧ (Bestuurderszaak.vordering none).bijRechtbank = true ∧
    Aangesprokene.meeAansprakelijk { bestuurder := false, feitelijkBeleidsbepaler := true } = true ∧ art2_9_aansprakelijk true true false = true := by cases v <;> cases b <;> decide +kernel

/-! ## Ontbinding en registratie (art. 2:301–2:303) -/

/-- De toestand waarin om ontbinding van een stichting wordt gevraagd (art. 2:301 lid 1). -/
@[artikel "2:301" 1]
inductive OntbindingsgrondStichting where
  /-- a: het vermogen is ten enenmale onvoldoende voor het doel, en genoeg geld binnen afzienbare tijd is in hoge mate onwaarschijnlijk. -/
  | vermogen (tenEnenmaleOnvoldoende aanvullingOnwaarschijnlijk : Bool)
  /-- b: het doel is bereikt of kan niet meer worden bereikt, en een ander doel komt niet in aanmerking. -/
  | doel (bereiktOfOnbereikbaar wijzigingMogelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:301 lid 1: de grond doet zich voor. -/
@[artikel "2:301" 1]
def OntbindingsgrondStichting.geldt : OntbindingsgrondStichting → Bool
  | .vermogen o a => o && a
  | .doel b w => b && !w

/-- Art. 2:301: de rechtbank ontbindt: op verzoek van een belanghebbende of het openbaar ministerie moet zij dat; ambtshalve (`none`) kan zij het tegelijk met de afwijzing van een verzoek om de statuten te wijzigen (art. 2:294). Uitkomst als bij de nv. -/
@[artikel "2:301" 1, artikel "2:301" 2]
def OntbindingsgrondStichting.beslissing (g : OntbindingsgrondStichting) (v : Option Stichtingsverzoeker) (verzoek294Afgewezen : Bool) : OntbindingsbeslissingNv :=
  if !g.geldt then .afwijzen else match v with
    | some v => if v == .belanghebbende || v == .openbaarMinisterie then .moetOntbinden else .afwijzen
    | none => if verzoek294Afgewezen then .magOntbinden else .afwijzen

/-- **Een stichting zonder geld en zonder uitzicht op geld moet weg, als iemand het vraagt.** Is het doel bereikt, dan kijkt de rechter eerst of zij iets anders nuttigs kan doen. Het bestuur zelf kan het zo niet vragen. -/
theorem art2_301_leeg (a : Bool) : (OntbindingsgrondStichting.vermogen true true).beslissing (some .openbaarMinisterie) a = .moetOntbinden ∧ (OntbindingsgrondStichting.vermogen true true).beslissing (some .belanghebbende) a = .moetOntbinden ∧ (OntbindingsgrondStichting.vermogen true false).beslissing (some .openbaarMinisterie) a = .afwijzen ∧
    (OntbindingsgrondStichting.vermogen false true).beslissing (some .openbaarMinisterie) a = .afwijzen ∧ (OntbindingsgrondStichting.doel true false).beslissing (some .openbaarMinisterie) a = .moetOntbinden ∧ (OntbindingsgrondStichting.doel true true).beslissing (some .openbaarMinisterie) a = .afwijzen ∧
    (OntbindingsgrondStichting.doel false false).beslissing (some .openbaarMinisterie) a = .afwijzen ∧ (OntbindingsgrondStichting.doel true false).beslissing (some .bestuur) a = .afwijzen ∧ (OntbindingsgrondStichting.doel true false).beslissing none true = .magOntbinden ∧ (OntbindingsgrondStichting.doel true false).beslissing none false = .afwijzen := by cases a <;> decide

/-- Waar een uitspraak over een stichting over gaat (art. 2:302). -/
@[artikel "2:302"]
inductive Stichtingsuitspraak where
  | registerGewijzigd | statutenGewijzigd | bestuurGewijzigdOfVoorzien | statutenwijzigingVernietigd
  /-- Bijvoorbeeld een bevel tot inzage. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:302: de griffier laat de uitspraak inschrijven: als zij in kracht van gewijsde is en over een van deze onderwerpen gaat. -/
@[artikel "2:302"]
def Stichtingsuitspraak.griffierSchrijftIn (u : Stichtingsuitspraak) (krachtVanGewijsde : Bool) : Bool := krachtVanGewijsde && u != .anders

-- Art. 2:303 vraagt bij faillissement en surseance dezelfde opgave aan het register als art. 2:51 bij een vereniging.
attribute [artikel "2:303"] art2_51_registerOpgave

/-- **Wijzigt de rechter het bestuur van een stichting, dan staat dat vanzelf in het register**, zodra er geen beroep meer mogelijk is. Bij een faillissement zorgt degene die het in de Staatscourant zet daar ook voor. -/
theorem art2_302_register (u : Stichtingsuitspraak) : u.griffierSchrijftIn false = false ∧ u.griffierSchrijftIn true = decide (u ≠ .anders) ∧ art2_51_registerOpgave true true true = true ∧ art2_51_registerOpgave true false true = false := by cases u <;> decide

end Wetgeving.BurgerlijkWetboek
