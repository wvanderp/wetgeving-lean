import Basis.Kalender
import Basis.Verwijzing
import Wetgeving.Europa.VerordeningOnlineTussenhandel.H01.Rechtsvordering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 3, titel 11: de collectieve actie (art. 3:305a–3:305e)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Eiserorganisatie.ontvankelijk` geeft de eisen van art. 3:305a met het lichtere regime van lid 6. De eisen gelden in deze vorm sinds 25 juni 2023, toen Richtlijn (EU) 2020/1828 is omgezet;
art. 119a van de Overgangswet laat oudere vorderingen onder het oude recht.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Eerst overleggen (art. 3:305a lid 3 onder c) -/

/-- Een verzoek tot overleg aan de verweerder (art. 3:305a lid 3 onder c, tweede zin). -/
@[artikel "3:305a" 3]
structure Overlegverzoek where
  /-- De dag waarop de verweerder het ontving. -/
  ontvangen : Dag
  /-- De dag waarop de vordering of het verzoek bij de rechter wordt ingesteld. -/
  ingesteld : Dag
  /-- "onder vermelding van het gevorderde" -/
  gevorderdeVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 3 onder c, tweede zin: is er in elk geval lang genoeg gewacht? Een termijn van twee weken "na de ontvangst", dus de vordering kan pas op de dag nadat zij om is. Het is een termijn uit de wet, dus de Algemene termijnenwet verlengt haar als zij in een weekend of op een feestdag eindigt. -/
@[artikel "3:305a" 3]
def Overlegverzoek.inElkGevalGenoeg (v : Overlegverzoek) : Bool := v.gevorderdeVermeld && (AlgemeneTermijnenwet.einddag v.ontvangen (.weken 2)).any (· < v.ingesteld)

/-- Wat de eiser aan overleg heeft gedaan (art. 3:305a lid 3 onder c). -/
@[artikel "3:305a" 3, artikel "3:305b" 2, artikel "3:305c" 2, artikel "3:305ca", artikel "3:305d" 2]
structure Overleg where
  /-- De rechter oordeelt dat de eiser "in de gegeven omstandigheden voldoende heeft getracht het gevorderde door het voeren van overleg met de verweerder te bereiken". Dat kan ook na korter wachten. -/
  voldoendeGetracht : Bool := false
  verzoek : Option Overlegverzoek := none
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 3 onder c: is er genoeg overlegd? -/
@[artikel "3:305a" 3, artikel "3:305b" 2, artikel "3:305c" 2, artikel "3:305ca", artikel "3:305d" 2]
def Overleg.genoeg (o : Overleg) : Bool := o.voldoendeGetracht || o.verzoek.any (·.inElkGevalGenoeg)

/-- **Wie op maandag 2 maart een brief met zijn eis bezorgt, kan op 17 maart naar de rechter, niet al op de 16e.** Een brief "wij willen praten" zonder eis geeft die zekerheid nooit; dan beslist de rechter of er genoeg is gedaan. Eindigen de twee weken op tweede paasdag (6 april 2026), dan loopt de termijn een dag langer. -/
theorem art3_305a_tweeWeken (v : Overlegverzoek) (h : v.gevorderdeVermeld = false) : let maart (d : Nat) := Datum.nr ⟨2026, 3, d⟩; let april (d : Nat) := Datum.nr ⟨2026, 4, d⟩; let na (ontvangen ingesteld : Dag) := ({ verzoek := some { ontvangen, ingesteld } } : Overleg).genoeg
    na (maart 2) (maart 16) = false ∧ na (maart 2) (maart 17) = true ∧ na (maart 23) (april 7) = false ∧ na (maart 23) (april 8) = true ∧ ({ verzoek := some v } : Overleg).genoeg = false ∧ ({} : Overleg).genoeg = false ∧ ({ voldoendeGetracht := true, verzoek := some v } : Overleg).genoeg = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, rfl, rfl⟩
  simp [Overleg.genoeg, Overlegverzoek.inElkGevalGenoeg, h]

/-! ## De stichting of vereniging (art. 3:305a) -/

/-- Wat er op de internetpagina moet staan (art. 3:305a lid 2 onder d). -/
@[artikel "3:305a" 2]
inductive Paginaonderdeel where
  /-- 1° -/
  | statuten
  /-- 2° -/
  | bestuursstructuur
  /-- 3° -/
  | verantwoordingToezicht
  /-- 4° -/
  | bestuursverslag
  /-- 5° -/
  | bezoldiging
  /-- 6° -/
  | doelstellingEnWerkwijze
  /-- 7° -/
  | standVanZaken
  /-- 8°, alleen als een bijdrage wordt gevraagd. -/
  | berekeningBijdrage
  /-- 9° -/
  | aansluitenEnBeeindigen
  deriving DecidableEq, Repr

/-- De negen onderdelen van art. 3:305a lid 2 onder d. -/
@[artikel "3:305a" 2]
def Paginaonderdeel.alle : List Paginaonderdeel := [.statuten, .bestuursstructuur, .verantwoordingToezicht, .bestuursverslag, .bezoldiging, .doelstellingEnWerkwijze, .standVanZaken, .berekeningBijdrage, .aansluitenEnBeeindigen]

/-- De onderdelen van art. 3:305a lid 2, na de aanhef (representatief). -/
@[artikel "3:305a" 2]
structure Waarborgen where
  /-- Voldoende representatief, gelet op achterban en omvang van de vorderingen. -/
  representatief : Bool := true
  /-- a: een toezichthoudend orgaan. De uitzondering voor een bestuur met niet-uitvoerende bestuurders is op 1 juli 2025 geschrapt, omdat art. 2:44a en 2:291a niet in werking zijn. Of zulke bestuurders toch als toezicht tellen, is invoer. -/
  toezicht : Bool := true
  /-- b -/
  inspraak : Bool := true
  /-- c: genoeg middelen en zeggenschap over de vordering. -/
  middelen : Bool := true
  /-- d -/
  pagina : List Paginaonderdeel := Paginaonderdeel.alle
  bijdrageGevraagd : Bool := false
  /-- e -/
  ervaring : Bool := true
  /-- f: de financier is een concurrent van de verweerder of afhankelijk van hem. -/
  financierVerdacht : Bool := false
  deriving DecidableEq, Repr

private def heeft (w : Waarborgen) (ps : List Paginaonderdeel) : Bool := ps.all fun p => w.pagina.contains p || (p == .berekeningBijdrage && !w.bijdrageGevraagd)

/-- De band met Nederland (art. 3:305a lid 3 onder b). Eén van de drie is genoeg. -/
@[artikel "3:305a" 3]
structure Rechtssfeer where
  /-- 1°: de rechtspersoon maakt "genoegzaam aannemelijk" dat het merendeel van de vertegenwoordigden zijn gewone verblijfplaats in Nederland heeft. Het hoeft niet vast te staan. -/
  merendeelHierAannemelijk : Bool := false
  /-- 2°: de verweerder heeft woonplaats in Nederland. -/
  verweerderWoontHier : Bool := false
  /-- 2°: "bijkomende omstandigheden wijzen op voldoende verbondenheid met de Nederlandse rechtssfeer". -/
  bijkomendeOmstandigheden : Bool := false
  /-- 3° -/
  gebeurtenisHier : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:305a" 3]
def Rechtssfeer.nauw (r : Rechtssfeer) : Bool := r.merendeelHierAannemelijk || (r.verweerderWoontHier && r.bijkomendeOmstandigheden) || r.gebeurtenisHier

/-- **Dat het gedaagde bedrijf in Nederland zit, is niet genoeg om hier voor de hele wereld te procederen**: er moeten bijkomende omstandigheden zijn. Wonen de meeste slachtoffers hier of gebeurde het hier, dan is dat alleen al genoeg. -/
theorem art3_305a_rechtssfeer : ({ verweerderWoontHier := true } : Rechtssfeer).nauw = false ∧ ({ bijkomendeOmstandigheden := true } : Rechtssfeer).nauw = false ∧ ({ verweerderWoontHier := true, bijkomendeOmstandigheden := true } : Rechtssfeer).nauw = true ∧ ({ merendeelHierAannemelijk := true } : Rechtssfeer).nauw = true ∧
    ({ gebeurtenisHier := true } : Rechtssfeer).nauw = true ∧ ({} : Rechtssfeer).nauw = false := by decide

/-- Wie via de rechtspersoon winst voor zichzelf wil maken (art. 3:305a lid 3 onder a). -/
@[artikel "3:305a" 3]
inductive Winstbeoger where
  /-- "de bestuurders betrokken bij de oprichting van de rechtspersoon" -/
  | bestuurderBijOprichting
  /-- "en hun opvolgers" -/
  | opvolger
  /-- Wie de rechtspersoon mee oprichtte, maar nooit bestuurder was. -/
  | oprichterZonderBestuur
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 3 onder a: staat zijn winstoogmerk de vordering in de weg? -/
@[artikel "3:305a" 3]
def Winstbeoger.telt (w : Winstbeoger) : Bool := w == .bestuurderBijOprichting || w == .opvolger

/-- De jaarstukken van een claimorganisatie (art. 3:305a lid 5). -/
@[artikel "3:305a" 5]
structure Claimjaarstukken where
  /-- Een jaarrekening "overeenkomstig het bepaalde voor verenigingen en stichtingen in … de artikelen 49 en 300 en in Titel 9 van Boek 2". -/
  jaarrekening : Bool := true
  /-- Een bestuursverslag, overeenkomstig dezelfde bepalingen. -/
  bestuursverslag : Bool := true
  /-- De dag waarop het laatste bestuursverslag is vastgesteld; `none`: er is er nog geen vastgesteld, zoals bij een nieuwe stichting. -/
  verslagVastgesteld : Option Dag := none
  /-- De dag waarop het op de internetpagina kwam. Beoordeeld na afloop van de acht dagen. -/
  verslagGepubliceerd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 5: is aan de verslagplicht voldaan? Het bestuursverslag moet "binnen acht dagen na vaststelling" op de internetpagina staan. -/
@[artikel "3:305a" 5]
def Claimjaarstukken.voldoet (j : Claimjaarstukken) : Bool := j.jaarrekening && j.bestuursverslag && j.verslagVastgesteld.all fun v =>
  j.verslagGepubliceerd.any fun p => decide (v ≤ p) && (AlgemeneTermijnenwet.einddag v (.dagen 8)).any (p ≤ ·)

/-- **Een claimstichting die haar jaarverslag drie weken laat liggen, voldoet niet.** Vastgesteld op maandag 4 mei 2026, dan moet het uiterlijk op 12 mei op de website staan. Vastgesteld op vrijdag 1 mei, dan is de achtste dag een zaterdag en is maandag 11 mei nog op tijd. -/
theorem art3_305a_achtDagen (j : Claimjaarstukken) (h : j.jaarrekening = false ∨ j.bestuursverslag = false) : let mei (d : Nat) := Datum.nr ⟨2026, 5, d⟩; let ok (v p : Option Dag) := ({ verslagVastgesteld := v, verslagGepubliceerd := p } : Claimjaarstukken).voldoet
    ok (some (mei 4)) (some (mei 12)) = true ∧ ok (some (mei 4)) (some (mei 13)) = false ∧ ok (some (mei 1)) (some (mei 11)) = true ∧ ok (some (mei 1)) (some (mei 12)) = false ∧ ok (some (mei 1)) (some (mei 20)) = false ∧ ok (some (mei 4)) (some (mei 4)) = true ∧ ok (some (mei 4)) (some (mei 3)) = false ∧ ok (some (mei 4)) none = false ∧ ok none none = true ∧ j.voldoet = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rcases h with h | h <;> simp [Claimjaarstukken.voldoet, h]

/-- Waarop het lichte regime kan steunen (art. 3:305a lid 6, eerste zin). -/
@[artikel "3:305a" 6]
structure Lichtegrond where
  ideeelDoel : Bool := false
  zeerBeperktFinancieelBelang : Bool := false
  /-- "de aard van de vordering van de rechtspersoon … daartoe aanleiding geeft" -/
  aardVordering : Bool := false
  /-- De aard van de vordering "van de personen tot bescherming van wier belangen de rechtsvordering strekt". Leeskeuze: "de vordering van" hoort ook hierbij. Andere lezing: de aard van die personen zelf, zodat hun kwetsbaarheid al genoeg kan zijn. -/
  aardVorderingPersonen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 6: is er een grond? "een ideëel doel en een zeer beperkt financieel belang", of de aard van de vordering van de rechtspersoon of van die van de vertegenwoordigde personen. -/
@[artikel "3:305a" 6]
def Lichtegrond.aanwezig (g : Lichtegrond) : Bool := (g.ideeelDoel && g.zeerBeperktFinancieelBelang) || g.aardVordering || g.aardVorderingPersonen

/-- **Een goed doel alleen is niet genoeg voor de lichte regels**: gaat het om veel geld, dan moet de aard van de vordering er aanleiding toe geven, die van de organisatie zelf of die van de mensen voor wie zij opkomt. -/
theorem art3_305a_ideeel : ({ ideeelDoel := true } : Lichtegrond).aanwezig = false ∧ ({ zeerBeperktFinancieelBelang := true } : Lichtegrond).aanwezig = false ∧ ({ ideeelDoel := true, zeerBeperktFinancieelBelang := true } : Lichtegrond).aanwezig = true ∧ ({ aardVordering := true } : Lichtegrond).aanwezig = true ∧
    ({ aardVorderingPersonen := true } : Lichtegrond).aanwezig = true ∧ ({} : Lichtegrond).aanwezig = false := by decide

/-- Een stichting of vereniging met haar vordering. -/
@[artikel "3:305a" 1, artikel "3:305a" 3, artikel "3:305a" 5, artikel "3:305a" 6]
structure Eiserorganisatie where
  /-- Lid 1: een stichting, of een vereniging met volledige rechtsbevoegdheid. -/
  volledigRechtsbevoegd : Bool := true
  /-- Lid 1: de belangen van de anderen zijn gelijksoortig. -/
  gelijksoortig : Bool := true
  /-- Lid 1: zij behartigt deze belangen "ingevolge haar statuten". -/
  volgensStatuten : Bool := true
  waarborgen : Waarborgen := {}
  /-- Lid 3 a: wie via de organisatie, rechtstreeks of middellijk, winst wil maken. -/
  winstVoor : List Winstbeoger := []
  rechtssfeer : Rechtssfeer := { gebeurtenisHier := true }
  /-- Lid 3 c. -/
  overleg : Overleg := { voldoendeGetracht := true }
  /-- Lid 5. -/
  jaarstukken : Claimjaarstukken := {}
  /-- Het gaat om een consumentenbelang uit Richtlijn (EU) 2020/1828. -/
  consumentenrichtlijn : Bool := false
  /-- Lid 6, eerste zin. -/
  lichteGrond : Lichtegrond := {}
  /-- Lid 6, tweede zin: de vordering strekt tot "schadevergoeding in geld". Herstel in een andere vorm telt niet. -/
  vordertSchadevergoedingInGeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:305a lid 3 onder a: is er een winstoogmerk dat aan ontvankelijkheid in de weg staat? -/
@[artikel "3:305a" 3]
def Eiserorganisatie.winstoogmerk (e : Eiserorganisatie) : Bool := e.winstVoor.any (·.telt)

/-- Art. 3:305a lid 2: aan alle waarborgen voldaan. De financieringseis (f) geldt alleen voor een belang uit de richtlijn. -/
@[artikel "3:305a" 2]
def Eiserorganisatie.waarborgenVoldaan (e : Eiserorganisatie) : Bool :=
  let w := e.waarborgen
  w.representatief && w.toezicht && w.inspraak && w.middelen && w.ervaring && !(e.consumentenrichtlijn && w.financierVerdacht) && heeft w Paginaonderdeel.alle

/-- Art. 3:305a lid 6: het lichte regime, dat de rechter *kan* toepassen. Dan vervallen lid 2 onder a–e en lid 5, maar schadevergoeding in geld vorderen kan niet. Bij een consumentenbelang uit de richtlijn blijven c en van d de nummers 7° en 8° gelden. Leeskeuze: de aanhef van lid 2
(representatief) en onderdeel f blijven altijd gelden, omdat lid 6 alleen "onderdelen a tot en met e" noemt. -/
@[artikel "3:305a" 6]
def Eiserorganisatie.lichtRegime (e : Eiserorganisatie) : Bool :=
  let w := e.waarborgen
  e.lichteGrond.aanwezig && !e.vordertSchadevergoedingInGeld && w.representatief && (!e.consumentenrichtlijn || (w.middelen && heeft w [.standVanZaken, .berekeningBijdrage] && !w.financierVerdacht))

/-- Art. 3:305a: kan de rechter de organisatie ontvankelijk verklaren? Lid 1 en 3 gelden ook in het lichte regime. -/
@[artikel "3:305a" 1, artikel "3:305a" 2, artikel "3:305a" 3, artikel "3:305a" 5, artikel "3:305a" 6]
def Eiserorganisatie.ontvankelijk (e : Eiserorganisatie) : Bool :=
  e.volledigRechtsbevoegd && e.gelijksoortig && e.volgensStatuten && !e.winstoogmerk && e.rechtssfeer.nauw && e.overleg.genoeg && ((e.waarborgenVoldaan && e.jaarstukken.voldoet) || e.lichtRegime)

/-- **Elke eis van art. 3:305a telt op zichzelf.** Voor wie aan alles voldoet, is één gebrek genoeg om niet ontvankelijk te zijn. Alleen de berekening van de bijdrage (8°) mag ontbreken, als er geen bijdrage wordt gevraagd. -/
theorem art3_305a_elkeEis : let e : Eiserorganisatie := {}; let met (w : Waarborgen) := { e with waarborgen := w }.ontvankelijk
    e.ontvankelijk = true ∧ { e with volledigRechtsbevoegd := false }.ontvankelijk = false ∧ { e with gelijksoortig := false }.ontvankelijk = false ∧ { e with volgensStatuten := false }.ontvankelijk = false ∧ { e with rechtssfeer := {} }.ontvankelijk = false ∧ { e with overleg := {} }.ontvankelijk = false ∧
    { e with jaarstukken := { jaarrekening := false } }.ontvankelijk = false ∧ met { representatief := false } = false ∧ met { toezicht := false } = false ∧ met { inspraak := false } = false ∧ met { middelen := false } = false ∧ met { ervaring := false } = false ∧
    Paginaonderdeel.alle.all (fun p => !met { pagina := Paginaonderdeel.alle.erase p, bijdrageGevraagd := true } && met { pagina := Paginaonderdeel.alle.erase p } == (p == .berekeningBijdrage)) = true := by decide +kernel

/-- **Wil een bestuurder van het eerste uur aan de zaak verdienen, of wie hem opvolgde, dan is de organisatie niet ontvankelijk.** Een oprichter die nooit bestuurder was, noemt onderdeel a niet. Ook het lichte regime helpt niet. -/
theorem art3_305a_winst : let mag (w : List Winstbeoger) (g : Lichtegrond) := Eiserorganisatie.ontvankelijk { winstVoor := w, lichteGrond := g }
    mag [.bestuurderBijOprichting] {} = false ∧ mag [.opvolger] {} = false ∧ mag [.oprichterZonderBestuur, .ander] {} = true ∧ mag [.ander, .opvolger] {} = false ∧ mag [.opvolger] { aardVordering := true } = false := by decide

/-- **Wie schadevergoeding in geld eist, ontkomt niet aan een raad van toezicht.** Het lichte regime geldt dan niet, hoe ideëel het doel ook is. Voor herstel in een andere vorm kan het wel gelden (`art3_305a_actiegroep`). -/
theorem art3_305a_schade (e : Eiserorganisatie) (h : e.vordertSchadevergoedingInGeld = true) (ht : e.waarborgen.toezicht = false) : e.ontvankelijk = false := by
  simp [Eiserorganisatie.ontvankelijk, Eiserorganisatie.lichtRegime, Eiserorganisatie.waarborgenVoldaan, h, ht]

/-- **Een actiegroep zonder toezichtsorgaan, jaarstukken of website kan wel een verbod vragen**, als haar doel ideëel is en er nauwelijks geld mee is gemoeid. Zij moet wel representatief zijn. Gaat het om een consumentenbelang uit de richtlijn, dan heeft zij ook middelen nodig en een pagina met de stand van zaken, en met de berekening als zij een
bijdrage vraagt, en mag de financier geen concurrent zijn. -/
theorem art3_305a_actiegroep : let w : Waarborgen := { toezicht := false, inspraak := false, middelen := false, pagina := [], ervaring := false }; let e : Eiserorganisatie := { waarborgen := w, jaarstukken := { jaarrekening := false }, lichteGrond := { ideeelDoel := true, zeerBeperktFinancieelBelang := true } }
    let consument (w : Waarborgen) := { e with consumentenrichtlijn := true, waarborgen := w }.ontvankelijk; let genoeg := { w with middelen := true, pagina := [.standVanZaken] }
    e.ontvankelijk = true ∧ { e with lichteGrond := {} }.ontvankelijk = false ∧ { e with vordertSchadevergoedingInGeld := true }.ontvankelijk = false ∧ { e with waarborgen := { w with representatief := false } }.ontvankelijk = false ∧ consument w = false ∧ consument genoeg = true ∧ consument { genoeg with middelen := false } = false ∧
    consument { genoeg with pagina := [] } = false ∧ consument { genoeg with bijdrageGevraagd := true } = false ∧ consument { genoeg with bijdrageGevraagd := true, pagina := [.standVanZaken, .berekeningBijdrage] } = true ∧ consument { genoeg with financierVerdacht := true } = false := by decide

/-- **Een concurrent mag een massaclaim financieren zolang het geen consumentenzaak is.** Onderdeel f geldt alleen voor belangen uit de richtlijn; daarbuiten moet de rechter het via de zeggenschap (c) oplossen. -/
theorem art3_305a_financier : Eiserorganisatie.ontvankelijk { waarborgen := { financierVerdacht := true } } = true ∧
    Eiserorganisatie.ontvankelijk { waarborgen := { financierVerdacht := true }, consumentenrichtlijn := true } = false := by decide

/-! ## Andere eisers (art. 3:305b, 3:305c en 3:305ca) -/

/-- Een organisatie of openbaar lichaam van de Europese lijst (art. 3:305c). -/
@[artikel "3:305c" 1, artikel "3:305c" 2]
structure BuitenlandseEiser where
  /-- Lid 1: geplaatst op de lijst van art. 5 lid 1 van Richtlijn (EU) 2020/1828. -/
  opLijst : Bool := true
  /-- Lid 1: "met zetel buiten Nederland". Op de lijst staan ook Nederlandse organisaties (art. 3:305e lid 3); voor hen geldt art. 3:305a. -/
  zetelBuitenNederland : Bool := true
  /-- Een openbaar lichaam, en geen organisatie. -/
  openbaarLichaam : Bool := false
  /-- Een organisatie moet de belangen "ingevolge haar doelstelling" behartigen. -/
  volgensDoelstelling : Bool := true
  /-- Aan een openbaar lichaam moet de behartiging zijn "toevertrouwd". -/
  toevertrouwd : Bool := false
  gelijksoortig : Bool := true
  /-- De vordering beschermt een belang uit de richtlijn; dan geldt lid 2 onder f van art. 3:305a. -/
  consumentenrichtlijn : Bool := true
  waarborgen : Waarborgen := {}
  rechtssfeer : Rechtssfeer := { gebeurtenisHier := true }
  overleg : Overleg := { voldoendeGetracht := true }
  deriving DecidableEq, Repr

/-- De eisen die art. 3:305c en 3:305ca allebei uit art. 3:305a overnemen: lid 2 onder c, d (7° en 8°) en e, en lid 3 onder b en c. -/
@[artikel "3:305c" 2, artikel "3:305ca"]
def overgenomenEisen (w : Waarborgen) (r : Rechtssfeer) (o : Overleg) : Bool := w.middelen && heeft w [.standVanZaken, .berekeningBijdrage] && w.ervaring && r.nauw && o.genoeg

/-- Art. 3:305c: is hij ontvankelijk? Onderdeel f geldt ook hier alleen "indien het gaat om" een belang uit de richtlijn. -/
@[artikel "3:305c" 1, artikel "3:305c" 2]
def BuitenlandseEiser.ontvankelijk (b : BuitenlandseEiser) : Bool :=
  b.opLijst && b.zetelBuitenNederland && b.gelijksoortig && (if b.openbaarLichaam then b.toevertrouwd else b.volgensDoelstelling) && overgenomenEisen b.waarborgen b.rechtssfeer b.overleg && !(b.consumentenrichtlijn && b.waarborgen.financierVerdacht)

/-- Wie een collectieve vordering kan instellen (art. 3:305a–3:305c). -/
@[artikel "3:305a" 1, artikel "3:305b" 1, artikel "3:305b" 2, artikel "3:305c" 1, artikel "3:305c" 2, artikel "3:305ca"]
inductive CollectieveEiser where
  | organisatie (e : Eiserorganisatie)
  /-- Art. 3:305b: een publiekrechtelijke rechtspersoon (art. 2:1) waaraan de belangen zijn toevertrouwd. Van art. 3:305a gelden alleen de overlegeis (lid 3 onder c) en de openbaarmaking (lid 4). Representativiteit, toezicht en wat er wordt gevorderd, zijn daarom geen invoer. -/
  | overheid (gelijksoortig toevertrouwd : Bool) (overleg : Overleg)
  /-- Art. 3:305c. -/
  | buitenlands (b : BuitenlandseEiser)
  /-- Art. 3:305ca: wie voor zakelijke gebruikers van platforms optreedt (art. 14 van Verordening (EU) 2019/1150). Van art. 3:305a gelden lid 2 c, d (7° en 8°) en e, lid 3 b en c, en lid 4. -/
  | platformhandel (eiser : VerordeningOnlineTussenhandel.Eiser) (eis : VerordeningOnlineTussenhandel.Eis) (gelijksoortig : Bool) (w : Waarborgen) (rechtssfeer : Rechtssfeer) (overleg : Overleg)
  deriving DecidableEq, Repr

@[artikel "3:305a" 1, artikel "3:305b" 1, artikel "3:305b" 2, artikel "3:305c" 1, artikel "3:305c" 2, artikel "3:305ca"]
def CollectieveEiser.ontvankelijk : CollectieveEiser → Bool
  | .organisatie e => e.ontvankelijk
  | .overheid gelijksoortig toevertrouwd overleg => gelijksoortig && toevertrouwd && overleg.genoeg
  | .buitenlands b => b.ontvankelijk
  | .platformhandel eiser eis gelijksoortig w sfeer overleg => VerordeningOnlineTussenhandel.vorderingArt14 eiser eis && gelijksoortig && overgenomenEisen w sfeer overleg

/-- **Een winkeliersclub kan een platform laten stoppen, maar geen schade voor haar leden eisen**: art. 3:305ca geldt alleen voor de vordering van art. 14 van de verordening. Voor geld moet zij aan heel art. 3:305a voldoen. -/
theorem art3_305ca_geenSchade (e : VerordeningOnlineTussenhandel.Eiser) (g : Bool) (w : Waarborgen) (r : Rechtssfeer) (o : Overleg) : (CollectieveEiser.platformhandel e .schadevergoeding g w r o).ontvankelijk = false := by
  simp [CollectieveEiser.ontvankelijk, VerordeningOnlineTussenhandel.art14_geenSchade]

/-- **Art. 3:305ca neemt de financierseis van lid 2 onder f niet over, maar een platform kan de club toch niet via het geld sturen**: dat verbiedt art. 14 lid 3 onder d van de verordening al. -/
theorem art3_305ca_financier (a b c d g : Bool) (eis : VerordeningOnlineTussenhandel.Eis) (w : Waarborgen) (r : Rechtssfeer) (o : Overleg) :
    (CollectieveEiser.platformhandel (.organisatie a b c true d) eis g w r o).ontvankelijk = false := by
  simp [CollectieveEiser.ontvankelijk, VerordeningOnlineTussenhandel.art14_lid3_financier]

/-- **Ook een platformzaak vraagt gelijksoortige belangen, geld, ervaring, overleg, een band met Nederland en een pagina met de stand van zaken.** Dat zijn de eisen die art. 3:305ca zelf stelt of uit art. 3:305a overneemt. -/
theorem art3_305ca_eisen (e : VerordeningOnlineTussenhandel.Eiser) (eis : VerordeningOnlineTussenhandel.Eis) (g : Bool) (w : Waarborgen) (r : Rechtssfeer) (o : Overleg)
    (h : (CollectieveEiser.platformhandel e eis g w r o).ontvankelijk = true) :
    g = true ∧ w.middelen = true ∧ w.ervaring = true ∧ o.genoeg = true ∧ r.nauw = true ∧ w.pagina.contains .standVanZaken = true ∧ (w.bijdrageGevraagd = true → w.pagina.contains .berekeningBijdrage = true) := by
  simp [CollectieveEiser.ontvankelijk, overgenomenEisen, heeft] at h
  simp_all
  intro hb
  simp_all

/-- **Zonder ledenraad of raad van toezicht kan een club wel een platform aanpakken, maar geen gewone massaclaim beginnen.** Elk van die twee gebreken is voor de massaclaim al genoeg, ook als zij verder representatief is. -/
theorem art3_305ca_licht : let platform (w : Waarborgen) := (CollectieveEiser.platformhandel (.organisatie true true false false true) .beeindigenOfVerbieden true w { gebeurtenisHier := true } { voldoendeGetracht := true }).ontvankelijk; let gewoon (w : Waarborgen) := (CollectieveEiser.organisatie { waarborgen := w }).ontvankelijk
    platform { toezicht := false, inspraak := false } = true ∧ platform { representatief := false, financierVerdacht := true, pagina := [.standVanZaken] } = true ∧ gewoon { toezicht := false } = false ∧ gewoon { inspraak := false } = false ∧ gewoon {} = true := by decide

/-- **Een gemeente hoeft niet representatief te zijn en mag ook geld eisen**: art. 3:305b neemt lid 2 en 6 van art. 3:305a niet over. Een stichting die niet representatief is, of zonder toezicht geld eist, is wel niet ontvankelijk. De gemeente moet overleggen, de belangen moeten haar zijn toevertrouwd en zij moeten gelijksoortig zijn. -/
theorem art3_305b_licht (o : Overleg) (b : Bool) : (CollectieveEiser.overheid true true o).ontvankelijk = o.genoeg ∧ (CollectieveEiser.overheid false b o).ontvankelijk = false ∧ (CollectieveEiser.overheid b false o).ontvankelijk = false ∧
    (CollectieveEiser.organisatie { waarborgen := { representatief := false }, vordertSchadevergoedingInGeld := true }).ontvankelijk = false ∧ (CollectieveEiser.organisatie { waarborgen := { toezicht := false }, lichteGrond := { aardVordering := true }, vordertSchadevergoedingInGeld := true }).ontvankelijk = false := by
  refine ⟨by simp [CollectieveEiser.ontvankelijk], by simp [CollectieveEiser.ontvankelijk], by simp [CollectieveEiser.ontvankelijk], by decide, by decide⟩

/-- **Een Belgische consumentenbond van de Europese lijst kan hier procederen, een Nederlandse organisatie niet via art. 3:305c.** De bond mag door een concurrent worden betaald als de vordering buiten de richtlijn valt, daarbinnen niet. Een organisatie heeft een passend doel nodig, een openbaar lichaam een opdracht; het een vervangt het ander
niet. -/
theorem art3_305c_eisen : let b : BuitenlandseEiser := {}; let verdacht : Waarborgen := { financierVerdacht := true }; let ok (b : BuitenlandseEiser) := (CollectieveEiser.buitenlands b).ontvankelijk
    ok b = true ∧ ok { b with zetelBuitenNederland := false } = false ∧ ok { b with opLijst := false } = false ∧ ok { b with gelijksoortig := false } = false ∧ ok { b with volgensDoelstelling := false, toevertrouwd := true } = false ∧ ok { b with openbaarLichaam := true } = false ∧ ok { b with openbaarLichaam := true, volgensDoelstelling := false, toevertrouwd := true } = true ∧
    ok { b with waarborgen := verdacht } = false ∧ ok { b with waarborgen := verdacht, consumentenrichtlijn := false } = true ∧ ok { b with waarborgen := { middelen := false } } = false ∧ ok { b with waarborgen := { ervaring := false } } = false ∧ ok { b with waarborgen := { pagina := [] } } = false ∧ ok { b with rechtssfeer := {} } = false ∧ ok { b with overleg := {} } = false ∧
    ok { b with waarborgen := { representatief := false, toezicht := false, inspraak := false, pagina := [.standVanZaken] } } = true ∧ ok { b with waarborgen := { bijdrageGevraagd := true, pagina := [.standVanZaken] } } = false := by decide

/-! ## Openbaarmaking en register (art. 3:305a lid 4 en 7) -/

/-- Hoe een uitspraak openbaar wordt gemaakt, zoals de rechter het bepaalt (art. 3:305a lid 4, 3:305d lid 1 en 6:241 lid 3 onder c). De veroordeelde maakt haar zelf openbaar of laat dat doen. -/
@[artikel "3:305a" 4, artikel "3:305d" 1]
structure Uitspraakpublicatie where
  /-- "op een door de rechter te bepalen wijze"; `none`: niets bepaald. -/
  wijze : Option String
  /-- "op kosten van de door de rechter aan te geven partij of partijen" -/
  kostenVoor : List String
  deriving DecidableEq, Repr

/-- Heeft de rechter alles bepaald: de wijze, en een of meer partijen in het geding die de kosten dragen? -/
@[artikel "3:305a" 4, artikel "3:305d" 1]
def Uitspraakpublicatie.volledig (p : Uitspraakpublicatie) (partijen : List String) : Bool := p.wijze.isSome && !p.kostenVoor.isEmpty && p.kostenVoor.all partijen.contains

/-- Art. 3:305a lid 4: kan de verweerder worden veroordeeld om de uitspraak zo openbaar te (laten) maken? Als een ontvankelijke eiser dat vordert. Art. 3:305b lid 2, 3:305c lid 2 en 3:305ca verklaren dit lid ook voor de andere eisers van toepassing. -/
@[artikel "3:305a" 4, artikel "3:305b" 2, artikel "3:305c" 2, artikel "3:305ca"]
def CollectieveEiser.openbaarmaking (e : CollectieveEiser) (gevorderd : Bool) (p : Uitspraakpublicatie) (partijen : List String) : Bool := e.ontvankelijk && gevorderd && p.volledig partijen

/-- **Ook een gemeente kan vragen dat de verliezer het vonnis in de krant zet**, en de rechter kan de kosten over beide partijen verdelen. Hij kan ze niet bij een buitenstaander leggen, en hij moet de wijze bepalen. Zonder vordering, of voor een eiser die niet ontvankelijk is, gebeurt er niets. -/
theorem art3_305a_lid4_krant (e : CollectieveEiser) (p : Uitspraakpublicatie) (ps : List String) (h : e.ontvankelijk = false) : let partijen := ["gemeente", "fabriek"]; let gemeente := CollectieveEiser.overheid true true { voldoendeGetracht := true }; let krant (k : List String) : Uitspraakpublicatie := { wijze := some "advertentie", kostenVoor := k }
    gemeente.openbaarmaking true (krant ["fabriek"]) partijen = true ∧ gemeente.openbaarmaking true (krant ["fabriek", "gemeente"]) partijen = true ∧ gemeente.openbaarmaking true (krant ["drukker"]) partijen = false ∧ gemeente.openbaarmaking true (krant ["fabriek", "drukker"]) partijen = false ∧ gemeente.openbaarmaking true (krant []) partijen = false ∧
    gemeente.openbaarmaking true { krant ["fabriek"] with wijze := none } partijen = false ∧ gemeente.openbaarmaking false (krant ["fabriek"]) partijen = false ∧ e.openbaarmaking true p ps = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by simp [CollectieveEiser.openbaarmaking, h]⟩

/-- Art. 3:305a lid 7: hoort deze vordering in het centrale register voor collectieve vorderingen? Leeskeuze: het register is er voor vorderingen "als bedoeld in dit artikel", en art. 3:305b, 3:305c en 3:305ca noemen lid 7 niet bij wat zij overnemen; daarom alleen die van een stichting of vereniging. Andere lezing: elke collectieve vordering van
deze titel. Het register "wordt gehouden door een bij algemene maatregel van bestuur aan te wijzen instantie"; naar die maatregel is niet gezocht. -/
@[artikel "3:305a" 7]
def CollectieveEiser.inRegister : CollectieveEiser → Bool
  | .organisatie _ => true
  | .overheid .. | .buitenlands _ | .platformhandel .. => false

/-- **De massaclaim van een stichting staat in het openbare register, voor die van een gemeente zegt de wet dat niet**, ook al kunnen zij allebei openbaarmaking van de uitspraak vragen. -/
theorem art3_305a_lid7_register (e : Eiserorganisatie) (a b g : Bool) (o : Overleg) (x : BuitenlandseEiser) (p : VerordeningOnlineTussenhandel.Eiser) (q : VerordeningOnlineTussenhandel.Eis) (w : Waarborgen) (r : Rechtssfeer) :
    (CollectieveEiser.organisatie e).inRegister = true ∧ (CollectieveEiser.overheid a b o).inRegister = false ∧ (CollectieveEiser.buitenlands x).inRegister = false ∧ (CollectieveEiser.platformhandel p q g w r o).inRegister = false := ⟨rfl, rfl, rfl, rfl⟩

vereist RichtlijnRepresentatieveVorderingen art "2" lid 1 voor Eiserorganisatie omdat "art. 3:305a lid 2 onder f en lid 6: welke belangen eronder vallen"
vereist RichtlijnRepresentatieveVorderingen art "5" lid 1 voor CollectieveEiser omdat "art. 3:305c: de lijst van bevoegde instanties"

/-! ## Het gerechtshof Den Haag (art. 3:305d) -/

/-- Wat het gerechtshof Den Haag op verzoek kan opleggen (art. 3:305d lid 1). -/
@[artikel "3:305d" 1]
inductive Hofmaatregel where
  /-- a: een overtreding van consumentenrecht laten staken. -/
  | staken
  /-- b: een gedragscode laten aanpassen die oneerlijke handelspraktijken bevordert. -/
  | gedragscodeAanpassen
  /-- c: de beschikking openbaar laten maken. -/
  | openbaarmaking
  /-- c: rectificatie, alleen bij een misleidende handelspraktijk (art. 6:193c–193g). De tekst zegt "op verzoek van de handelaar"; bedoeld lijkt: op verzoek van de organisatie, tegen de handelaar. -/
  | rectificatie
  deriving DecidableEq, Repr

/-- Een verzoek aan het gerechtshof Den Haag (art. 3:305d lid 1 en 2). -/
@[artikel "3:305d" 1, artikel "3:305d" 2]
structure Hofverzoek where
  /-- Lid 1: een stichting, of een vereniging met volledige rechtsbevoegdheid. -/
  volledigRechtsbevoegd : Bool := true
  /-- Lid 1: zij heeft "krachtens haar statuten tot taak … de bescherming van gelijksoortige belangen van andere personen". -/
  statutaireTaak : Bool := true
  /-- Lid 2 met art. 3:305a lid 3 onder c. -/
  overleg : Overleg := { voldoendeGetracht := true }
  /-- a: de verweerder overtreedt een bepaling uit onderdeel a van de bijlage bij de Wet handhaving consumentenbescherming. -/
  overtreding : Bool := false
  /-- b en c: de verweerder is houder van een gedragscode (art. 6:193a onder i). -/
  gedragscodehouder : Bool := false
  /-- b en c: die gedragscode "een handelen in strijd met de artikelen 193a tot en met 193i van Boek 6 bevordert". -/
  codeBevordertOneerlijkheid : Bool := false
  /-- c: er is een misleidende handelspraktijk (art. 6:193c–193g). -/
  misleidend : Bool := false
  /-- Welke bevelen het hof in dezelfde beschikking geeft. -/
  bevolen : List Hofmaatregel := []
  deriving DecidableEq, Repr

/-- Art. 3:305d lid 1 en 2: kan de verzoeker met dit verzoek bij het hof terecht? -/
@[artikel "3:305d" 1, artikel "3:305d" 2]
def Hofverzoek.toegang (h : Hofverzoek) : Bool := h.volledigRechtsbevoegd && h.statutaireTaak && h.overleg.genoeg

/-- Art. 3:305d lid 1 onder a en b: is er een grond voor dit bevel? Openbaarmaking en rectificatie zijn geen bevel in deze zin. -/
@[artikel "3:305d" 1]
def Hofverzoek.bevelsgrond (h : Hofverzoek) : Hofmaatregel → Bool
  | .staken => h.overtreding
  | .gedragscodeAanpassen => h.gedragscodehouder && h.codeBevordertOneerlijkheid
  | .openbaarmaking | .rectificatie => false

/-- Art. 3:305d lid 1 en 2: kan het hof de maatregel opleggen? Openbaar gemaakt wordt "de beschikking, bedoeld in de onderdelen a en b", dus er moet een van die bevelen zijn, en alleen de houder van een gedragscode als onder b kan ertoe worden veroordeeld. Leeskeuze: rectificatie kan "tevens", dus ook alleen naast zo'n bevel. Andere lezing: rectificatie kan ook
de enige maatregel zijn. -/
@[artikel "3:305d" 1, artikel "3:305d" 2]
def Hofverzoek.mogelijk (h : Hofverzoek) (m : Hofmaatregel) : Bool := h.toegang && match m with
  | .staken | .gedragscodeAanpassen => h.bevelsgrond m
  | .openbaarmaking => h.bevelsgrond .gedragscodeAanpassen && h.bevolen.any h.bevelsgrond
  | .rectificatie => h.misleidend && h.bevolen.any h.bevelsgrond

/-- Art. 3:305d lid 1, slot: kan het hof de maatregel zo opleggen? Bij openbaarmaking en rectificatie bepaalt het de wijze en wie van de partijen de kosten draagt, net als bij art. 3:305a lid 4. -/
@[artikel "3:305d" 1]
def Hofverzoek.oplegbaar (h : Hofverzoek) (m : Hofmaatregel) (p : Option Uitspraakpublicatie) (partijen : List String) : Bool := h.mogelijk m && match m with
  | .staken | .gedragscodeAanpassen => true
  | .openbaarmaking | .rectificatie => p.any (·.volledig partijen)

/-- **Wie een nette gedragscode beheert, heeft van het hof niets te vrezen.** Alleen als de code oneerlijke handelspraktijken bevordert, kan het hof haar laten aanpassen, en pas als het een bevel geeft, kan het de houder die beschikking openbaar laten maken. Een bevel waarvoor geen grond is, telt daarvoor niet. -/
theorem art3_305d_gedragscode : let h : Hofverzoek := { gedragscodehouder := true, codeBevordertOneerlijkheid := true, bevolen := [.gedragscodeAanpassen] }; let netjes := { h with codeBevordertOneerlijkheid := false }
    h.mogelijk .gedragscodeAanpassen = true ∧ h.mogelijk .openbaarmaking = true ∧ netjes.mogelijk .gedragscodeAanpassen = false ∧ netjes.mogelijk .openbaarmaking = false ∧ { netjes with overtreding := true, bevolen := [.staken] }.mogelijk .openbaarmaking = false ∧ { h with bevolen := [] }.mogelijk .openbaarmaking = false ∧ { h with bevolen := [.staken] }.mogelijk .openbaarmaking = false ∧
    { h with bevolen := [.staken], overtreding := true }.mogelijk .openbaarmaking = true ∧ { h with gedragscodehouder := false }.mogelijk .gedragscodeAanpassen = false ∧ { h with gedragscodehouder := false, overtreding := true, bevolen := [.staken] }.mogelijk .openbaarmaking = false ∧ { h with bevolen := [.openbaarmaking] }.mogelijk .openbaarmaking = false ∧ h.mogelijk .staken = false := by decide

/-- **Alleen een stichting of een vereniging met volledige rechtsbevoegdheid kan naar het hof, en pas na overleg.** Een informele vereniging kan het niet, ook niet met een passende taak in haar statuten. Een rectificatie komt alleen bij misleiding en naast een bevel, en het hof bepaalt hoe en op wiens kosten. -/
theorem art3_305d_verzoeker : let h : Hofverzoek := { overtreding := true, misleidend := true, bevolen := [.staken] }; let krant : Uitspraakpublicatie := { wijze := some "advertentie", kostenVoor := ["handelaar"] }; let partijen := ["bond", "handelaar"]
    h.mogelijk .staken = true ∧ { h with volledigRechtsbevoegd := false }.mogelijk .staken = false ∧ { h with statutaireTaak := false }.mogelijk .staken = false ∧ { h with overleg := {} }.mogelijk .staken = false ∧ h.mogelijk .rectificatie = true ∧ { h with misleidend := false }.mogelijk .rectificatie = false ∧ { h with bevolen := [] }.mogelijk .rectificatie = false ∧
    h.oplegbaar .staken none partijen = true ∧ h.oplegbaar .rectificatie (some krant) partijen = true ∧ h.oplegbaar .rectificatie none partijen = false ∧ h.oplegbaar .rectificatie (some { krant with kostenVoor := [] }) partijen = false ∧ { h with overtreding := false }.oplegbaar .staken none partijen = false := by decide

vereist WetHandhavingConsumentenbescherming voor Hofverzoek omdat "art. 3:305d lid 1 onder a: de bepalingen in onderdeel a van de bijlage"

/-- Waarover rond een collectieve actie kan worden geprocedeerd (art. 3:305a en 3:305d). -/
@[artikel "3:305d" 1, artikel "3:305d" 3, artikel "3:305d" 4]
inductive Collectiefgeschil where
  /-- Het verzoek van art. 3:305d lid 1. -/
  | verzoekHof
  /-- Lid 4: de tenuitvoerlegging van wat het hof oplegde. -/
  | tenuitvoerlegging
  /-- Lid 4: de veroordeling tot betaling van een dwangsom, als die is opgelegd. -/
  | dwangsom
  /-- Een vordering van art. 3:305a–3:305ca; daarvoor wijst deze titel geen rechter aan. -/
  | vordering
  deriving DecidableEq, Repr

/-- Art. 3:305d lid 1 en 4: beslist het gerechtshof Den Haag, en bij de geschillen van lid 4 "bij uitsluiting"? -/
@[artikel "3:305d" 1, artikel "3:305d" 4]
def Collectiefgeschil.hofDenHaag (g : Collectiefgeschil) : Bool := g != .vordering

/-- Art. 3:305d lid 3: moet de zaak onverwijld worden behandeld? Dat zegt het lid alleen van het verzoek. -/
@[artikel "3:305d" 3]
def Collectiefgeschil.onverwijld (g : Collectiefgeschil) : Bool := g == .verzoekHof

/-- **Ruzie over de dwangsom gaat ook naar het hof in Den Haag, niet naar de gewone rechter in kort geding** (lid 4). Een massaclaim volgens art. 3:305a begint daar niet. Alleen voor het verzoek zelf zegt de wet dat het onverwijld wordt behandeld (lid 3). -/
theorem art3_305d_lid4_dwangsom : [Collectiefgeschil.verzoekHof, .tenuitvoerlegging, .dwangsom, .vordering].map (fun g => (g.hofDenHaag, g.onverwijld)) = [(true, true), (true, false), (true, false), (false, false)] := by decide

/-! ## Aanwijzing om in het buitenland te procederen (art. 3:305e) -/

/-- Wat uit de informatie op de internetpagina moet blijken (art. 3:305e lid 2 onder a, b en c). -/
@[artikel "3:305e" 2]
inductive Aanwijzingsinformatie where
  /-- a: het statutaire belang en de twaalf maanden openbare behartiging. -/
  | belangEnActiviteit
  /-- b: "wat de algemene financieringsbronnen van de rechtspersoon zijn". -/
  | financieringsbronnen
  /-- c: geen faillissement, surseance of openbaar akkoord. -/
  | geenInsolventie
  deriving DecidableEq, Repr

/-- Financiële problemen van de rechtspersoon (art. 3:305e lid 2 onder c). -/
@[artikel "3:305e" 2]
inductive Insolventiefeit where
  | faillietVerklaard | faillissementVerzocht | surseanceVerleend
  /-- Zij probeert een akkoord te bereiken; `openbaar`: via de openbare akkoordprocedure van art. 369 lid 6 van de Faillissementswet. -/
  | akkoord (openbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:305e lid 2 onder c: staat dit de aanwijzing in de weg? De besloten akkoordprocedure noemt het onderdeel niet. -/
@[artikel "3:305e" 2]
def Insolventiefeit.telt : Insolventiefeit → Bool
  | .faillietVerklaard | .faillissementVerzocht | .surseanceVerleend => true
  | .akkoord openbaar => openbaar

/-- De voorwaarden waaronder de minister een Nederlandse organisatie aanwijst om in andere landen te procederen (art. 3:305e lid 1 en 2). De nadere regels van de algemene maatregel van bestuur en de ministeriële regeling (lid 4) staan hier niet in; daarnaar is niet gezocht. -/
@[artikel "3:305e" 1, artikel "3:305e" 2]
structure Aanwijzingsaanvraag where
  organisatie : Eiserorganisatie := {}
  /-- Lid 1: "met zetel in Nederland". -/
  zetelInNederland : Bool := true
  /-- a: behartigt consumentenbelangen uit bijlage I bij de richtlijn, volgens haar statuten. -/
  consumentenbelang : Bool := true
  /-- a: het aantal maanden dat zij die belangen vóór het verzoek "daadwerkelijk openbaar heeft behartigd". Hoelang zij bestaat, telt niet. -/
  maandenActief : Nat
  /-- c -/
  insolventie : List Insolventiefeit := []
  /-- Wat "uit de informatie op haar internetpagina blijkt". -/
  blijktUitPagina : List Aanwijzingsinformatie := [.belangEnActiviteit, .financieringsbronnen, .geenInsolventie]
  deriving DecidableEq, Repr

/-- Art. 3:305e lid 1 en 2: wijst de minister aan? Van art. 3:305a gelden lid 2 a, b en d, lid 3 a en lid 5; ervaring (e), middelen (c) en representativiteit niet. -/
@[artikel "3:305e" 1, artikel "3:305e" 2]
def Aanwijzingsaanvraag.aangewezen (a : Aanwijzingsaanvraag) : Bool :=
  let o := a.organisatie
  o.volledigRechtsbevoegd && a.zetelInNederland && o.waarborgen.toezicht && o.waarborgen.inspraak && !o.winstoogmerk && o.jaarstukken.voldoet && a.consumentenbelang && decide (12 ≤ a.maandenActief) && !a.insolventie.any (·.telt) &&
    [Aanwijzingsinformatie.belangEnActiviteit, .financieringsbronnen, .geenInsolventie].all a.blijktUitPagina.contains && heeft o.waarborgen Paginaonderdeel.alle

/-- **De minister kan een organisatie aanwijzen om in het buitenland te procederen die hier zelf niet ontvankelijk is**: naar ervaring, middelen en representativiteit kijkt hij niet. Heeft zij de belangen pas elf maanden daadwerkelijk behartigd, dan is dat te kort, ook als zij al tien jaar bestaat. -/
theorem art3_305e_lichter : let o : Eiserorganisatie := { waarborgen := { ervaring := false, middelen := false, representatief := false } }
    Aanwijzingsaanvraag.aangewezen { organisatie := o, maandenActief := 12 } = true ∧ o.ontvankelijk = false ∧ Aanwijzingsaanvraag.aangewezen { organisatie := o, maandenActief := 11 } = false := by decide

/-- **Een Belgische vereniging wijst onze minister niet aan, en ook niet een organisatie die op haar website zwijgt over een faillissement**, zelfs als er niets aan de hand is. Elke andere voorwaarde telt ook op zichzelf. Een besloten akkoord met schuldeisers staat niet in de weg, een openbaar wel. -/
theorem art3_305e_eisen : let a : Aanwijzingsaanvraag := { maandenActief := 12 }; let met (o : Eiserorganisatie) := { a with organisatie := o }.aangewezen; let alles : List Aanwijzingsinformatie := [.belangEnActiviteit, .financieringsbronnen, .geenInsolventie]
    a.aangewezen = true ∧ { a with zetelInNederland := false }.aangewezen = false ∧ { a with consumentenbelang := false }.aangewezen = false ∧ alles.all (fun i => !{ a with blijktUitPagina := alles.erase i }.aangewezen) = true ∧
    [Insolventiefeit.faillietVerklaard, .faillissementVerzocht, .surseanceVerleend, .akkoord true, .akkoord false].map (fun i => { a with insolventie := [i] }.aangewezen) = [false, false, false, false, true] ∧ met { volledigRechtsbevoegd := false } = false ∧ met { waarborgen := { toezicht := false } } = false ∧ met { waarborgen := { inspraak := false } } = false ∧
    met { winstVoor := [.opvolger] } = false ∧ met { jaarstukken := { jaarrekening := false } } = false ∧ met { waarborgen := { pagina := Paginaonderdeel.alle.erase .statuten } } = false := by decide

/-- Wie wordt aangewezen, heeft zijn statuten, bestuur, doel en werkwijze op de internetpagina staan. -/
theorem Aanwijzingsaanvraag.aangewezen_pagina (a : Aanwijzingsaanvraag) (h : a.aangewezen = true) :
    a.organisatie.waarborgen.pagina.contains .statuten = true ∧
    a.organisatie.waarborgen.pagina.contains .bestuursstructuur = true ∧
    a.organisatie.waarborgen.pagina.contains .doelstellingEnWerkwijze = true := by
  simp only [aangewezen, heeft, Paginaonderdeel.alle, List.all_cons, Bool.and_eq_true] at h
  have hp := h.2
  simp_all

/-- Wat de minister na de aanwijzing moet doen (art. 3:305e lid 3). -/
@[artikel "3:305e" 3]
inductive Aanwijzingsvervolg where
  /-- De rechtspersoon op de lijst van art. 5 lid 1 van de richtlijn plaatsen. -/
  | opLijstPlaatsen
  /-- De lijst, met naam en doelstelling, aan de Europese Commissie meedelen. -/
  | meedelenAanCommissie
  deriving DecidableEq, Repr

/-- Art. 3:305e lid 3: aangewezen betekent: op de lijst, en gemeld bij de Commissie. -/
@[artikel "3:305e" 3]
def Aanwijzingsaanvraag.vervolg (a : Aanwijzingsaanvraag) : List Aanwijzingsvervolg := if a.aangewezen then [.opLijstPlaatsen, .meedelenAanCommissie] else []

/-- Een aanwijzing als bevoegde instantie (art. 3:305e lid 1 en 4). -/
@[artikel "3:305e" 1, artikel "3:305e" 4]
structure Instantieaanwijzing where
  vanaf : Dag
  /-- Lid 4: de dag waarop zij is ingetrokken. Wanneer dat kan, en of zij korter kan duren, staat in de algemene maatregel van bestuur van lid 4; daarnaar is niet gezocht. -/
  ingetrokkenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:305e lid 1 en 4: geldt de aanwijzing op dag `op`? Zij eindigt vanzelf na vijf jaar, of eerder door intrekking. -/
@[artikel "3:305e" 1, artikel "3:305e" 4]
def Instantieaanwijzing.geldt (a : Instantieaanwijzing) (op : Dag) : Bool := decide (a.vanaf ≤ op) && decide (op ≤ jarenLater a.vanaf 5) && !a.ingetrokkenOp.any (· ≤ op)

/-- **Na vijf jaar moet de organisatie een nieuwe aanwijzing vragen, en een ingetrokken aanwijzing is meteen voorbij.** Aangewezen op 1 maart 2026, dan is 1 maart 2031 de laatste dag. Ingetrokken op 1 maart 2027, dan geldt zij tot en met 28 februari. -/
theorem art3_305e_vijfJaar : let a : Instantieaanwijzing := { vanaf := Datum.nr ⟨2026, 3, 1⟩ }; let weg := { a with ingetrokkenOp := some (Datum.nr ⟨2027, 3, 1⟩) }
    a.geldt (Datum.nr ⟨2026, 2, 28⟩) = false ∧ a.geldt (Datum.nr ⟨2026, 3, 1⟩) = true ∧ a.geldt (Datum.nr ⟨2031, 3, 1⟩) = true ∧ a.geldt (Datum.nr ⟨2031, 3, 2⟩) = false ∧ weg.geldt (Datum.nr ⟨2027, 2, 28⟩) = true ∧ weg.geldt (Datum.nr ⟨2027, 3, 1⟩) = false ∧ weg.geldt (Datum.nr ⟨2028, 3, 1⟩) = false := by decide +kernel

vereist RichtlijnRepresentatieveVorderingen art "4" lid 3 voor Aanwijzingsaanvraag omdat "art. 3:305e lid 1: de aanwijzing als bevoegde instantie"
vereist Faillissementswet art "369" lid 6 voor Insolventiefeit omdat "art. 3:305e lid 2 onder c: de openbare akkoordprocedure"

end Wetgeving.BurgerlijkWetboek
