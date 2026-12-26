import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Gemeentewet, hoofdstuk IX: vragen, interpellatie en raadsonderzoek (art. 155–155h)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 155: vragen en interpellatie -/

/-- Hoe een raadslid het bestuur bevraagt (art. 155). -/
@[artikel "155" 1, artikel "155" 2]
inductive Raadsvraag where
  /-- Lid 1: mondelinge of schriftelijke vragen. -/
  | vraag
  /-- Lid 2: interpellatie over een onderwerp buiten de agenda, met verlof van de raad. -/
  | interpellatie (opAgenda verlofRaad : Bool)
  deriving DecidableEq, Repr

/-- Art. 155: vragen stellen is een recht van elk lid; voor een interpellatie is een meerderheid nodig. -/
@[artikel "155" 1, artikel "155" 2]
def Raadsvraag.toegestaan : Raadsvraag → Bool
  | .vraag => true
  | .interpellatie opAgenda verlof => !opAgenda && verlof

/-! ## Art. 155a: het onderzoek -/

/-- Een onderzoek van de raad naar het bestuur van college of burgemeester (art. 155a). -/
@[artikel "155a"]
structure Raadsonderzoek where
  /-- Lid 1: een of meer raadsleden stellen het voor. -/
  voorstellers : Nat
  /-- Lid 2. -/
  onderwerpOmschreven : Bool
  toelichting : Bool
  /-- Lid 8: eerst een verordening met nadere regels, ook over ambtelijke bijstand. -/
  verordeningMetBijstand : Bool
  /-- Lid 3: de leden van de commissie: zijn zij raadslid? -/
  leden : List Bool
  /-- Lid 4 met art. 82 lid 3: evenwichtige vertegenwoordiging. -/
  evenwichtig : Bool
  deriving DecidableEq, Repr

/-- Art. 155a lid 1–4 en 8: het onderzoek is goed ingesteld. -/
@[artikel "155a" 1, artikel "155a" 2, artikel "155a" 3, artikel "155a" 4, artikel "155a" 8]
def Raadsonderzoek.goedIngesteld (o : Raadsonderzoek) : Bool :=
  decide (1 ≤ o.voorstellers) && o.onderwerpOmschreven && o.toelichting && o.verordeningMetBijstand &&
    decide (3 ≤ o.leden.length) && o.leden.all id && o.evenwichtig

/-- Art. 155a lid 5 en 155g lid 8: de commissie kan haar bevoegdheden alleen met drie aanwezige leden gebruiken, hoe groot zij ook is. -/
@[artikel "155a" 5, artikel "155g" 8]
def onderzoekscommissieBevoegd (aanwezig : Nat) : Bool := decide (3 ≤ aanwezig)

/-- Een commissie van precies drie leden staat dus stil zodra er een ziek is. -/
theorem onderzoekscommissie_drieLeden (aanwezig : Nat) (h : aanwezig ≤ 3) :
    onderzoekscommissieBevoegd aanwezig = true ↔ aanwezig = 3 := by
  simp only [onderzoekscommissieBevoegd, decide_eq_true_eq]; omega

/-- Art. 155a lid 6 en 155g lid 9: het onderzoek loopt door als de raad aftreedt. -/
@[artikel "155a" 6, artikel "155g" 9]
def onderzoekLooptDoor (_raadAfgetreden : Bool) : Bool := true

/-- Regels die voor een onderzoekscommissie overeenkomstig gelden (art. 155a lid 4 en 155g lid 7). -/
@[artikel "155a" 4, artikel "155g" 7]
inductive Onderzoeksregel where
  /-- Art. 22. -/
  | onschendbaarheid
  /-- Art. 23 lid 4 en 5. -/
  | geheimhoudingBeslotenVergadering
  /-- Art. 82 lid 3. -/
  | evenwichtigeSamenstelling
  /-- Art. 87 en 89: geheimhouding opleggen, dulden en opheffen. -/
  | geheimhoudingOpleggen
  /-- Art. 88: geheime informatie doorgeven. -/
  | geheimVerstrekken
  deriving DecidableEq, Repr

/-- Art. 155a lid 4 en 155g lid 5 en 7: geldt de regel? Voor de gemeenschappelijke commissie verwijst art. 155g lid 7 naar "artikel 86,
eerste lid", dat is vervallen toen de geheimhouding naar art. 87–89 ging. Interpretatiekeuze: letterlijk gelezen, dus zij kan geen
geheimhouding opleggen. Wie de verwijzing als vergissing leest, komt bij art. 87 en 89 uit. -/
@[artikel "155a" 4, artikel "155g" 5, artikel "155g" 7]
def Onderzoeksregel.geldt (gemeenschappelijk : Bool) : Onderzoeksregel → Bool
  | .geheimVerstrekken => false
  | .geheimhoudingBeslotenVergadering | .geheimhoudingOpleggen => !gemeenschappelijk
  | .onschendbaarheid | .evenwichtigeSamenstelling => true

/-- Art. 155a lid 7 en 155g lid 10 met art. 19 Bekendmakingswet: zijn het besluit tot onderzoek, de instelling van de commissie en elke wijziging van
het onderwerp raadpleegbaar? -/
@[artikel "155a" 7, artikel "155g" 10]
def onderzoeksbesluitenRaadpleegbaar (besluiten : List Bekendmakingswet.Beschikbaarstelling) : Bool := besluiten.all (·.voldoet)

/-- Verandert de raad onderweg het onderwerp, dan moet ook die wijziging te vinden zijn. -/
theorem onderzoeksbesluiten_ookWijziging (b w : Bekendmakingswet.Beschikbaarstelling) (h : w.voldoet = false) : onderzoeksbesluitenRaadpleegbaar [b, w] = false := by
  simp [onderzoeksbesluitenRaadpleegbaar, h]

/-! ## Art. 155b–155e: verplichtingen en verschoning -/

/-- Wie voor de commissie moet meewerken (art. 155b lid 1). Ook na afloop van de functie. -/
@[artikel "155b" 1, artikel "155c" 1, artikel "155e" 3]
inductive Onderzochte where
  | raadslid | burgemeester | wethouder | rekenkamerlid
  /-- Lid van een commissie van dit orgaan. -/
  | commissielid (van : Orgaan)
  /-- Ambtenaar (ook van politie) in dienst van of ondergeschikt aan het gemeentebestuur. -/
  | ambtenaar
  /-- Ieder ander, zoals een aannemer of een inwoner. -/
  | burger
  deriving DecidableEq, Repr

/-- Art. 155b lid 1 en 155c lid 1 en 3: is deze persoon verplicht stukken te geven, te verschijnen en te getuigen? Burgers niet. -/
@[artikel "155b" 1, artikel "155c" 1, artikel "155c" 3]
def Onderzochte.verplicht (o : Onderzochte) : Bool := o != .burger

/-- Art. 155b lid 3: alle gevorderde medewerking geldt alleen voor ambtenaren, en niet voor oud-ambtenaren. -/
@[artikel "155b" 3]
def Onderzochte.alleMedewerking (o : Onderzochte) (nogInDienst : Bool) : Bool := o == .ambtenaar && nogInDienst

/-- Art. 155e lid 3: wie zich op het openbaar belang kan beroepen: de kant van het bestuur, niet de raad en zijn commissies. -/
@[artikel "155e" 3]
def Onderzochte.kanOpenbaarBelangInroepen : Onderzochte → Bool
  | .burgemeester | .wethouder | .ambtenaar => true
  | .commissielid van => van != .raad
  | _ => false

/-- Wat iemand aanvoert om niet te antwoorden (art. 155e). -/
@[artikel "155e"]
structure Weigering where
  /-- Lid 1: een geheim waarvan openbaring het beroep of de onderneming onevenredig schaadt. -/
  onevenredigeSchadeBeroepOfOnderneming : Bool := false
  /-- Lid 2: ambts- of beroepsgeheim, over wat hem als zodanig is toevertrouwd. -/
  beroepsgeheim : Bool := false
  /-- Lid 3: strijd met het openbaar belang. -/
  openbaarBelang : Bool := false
  /-- Lid 4: de commissie verlangt bevestiging; dan of het college of de burgemeester bevestigde. -/
  bevestiging : Option Bool := none
  /-- Art. 155b lid 2: het stuk komt van de EU of het Rijk en kennisneming kan schaden; dan of de minister toestemming gaf. -/
  schadeEuOfStaat : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 155b lid 2 en 155e lid 1–4: mag deze persoon weigeren? -/
@[artikel "155b" 2, artikel "155e" 1, artikel "155e" 2, artikel "155e" 3, artikel "155e" 4]
def Weigering.gerechtvaardigd (w : Weigering) (o : Onderzochte) : Bool :=
  !o.verplicht || w.onevenredigeSchadeBeroepOfOnderneming || w.beroepsgeheim || w.schadeEuOfStaat == some false ||
    (w.openbaarBelang && o.kanOpenbaarBelangInroepen && w.bevestiging != some false)

/-- Alleen een beroep op het openbaar belang: een raadslid moet antwoorden, een wethouder niet, tenzij het college hem niet steunt. -/
example : ({ openbaarBelang := true } : Weigering).gerechtvaardigd .raadslid = false ∧
    ({ openbaarBelang := true } : Weigering).gerechtvaardigd .wethouder = true ∧
    ({ openbaarBelang := true, bevestiging := some false } : Weigering).gerechtvaardigd .wethouder = false := by decide

/-- Art. 155e lid 4: wie het beroep op het openbaar belang bevestigt. -/
@[artikel "155e" 4]
def art155e_lid4_bevestiger (overBestuurVanBurgemeester : Bool) : Orgaan :=
  if overBestuurVanBurgemeester then .burgemeester else .college

/-! ## Art. 155c en 155d: horen -/

/-- Een verhoor (art. 155c). -/
@[artikel "155c"]
structure Verhoor where
  /-- Lid 2: de gehoorde is zelf lid van de commissie. -/
  gehoordeIsCommissielid : Bool := false
  /-- Lid 5: de commissie wil een eed of belofte. -/
  eedVerlangd : Bool := false
  eedAfgelegd : Bool := false
  /-- Lid 6: plaats en tijd zijn tijdig bekendgemaakt. -/
  bekendgemaakt : Bool := true
  /-- Lid 7: het verhoor is niet openbaar. -/
  besloten : Bool := false
  /-- Lid 8: de getuige wordt zonder bijstand gehoord, hoewel hij die wil. -/
  bijstandGeweigerd : Bool := false
  /-- Lid 7 en 8: er zijn gewichtige redenen. -/
  gewichtigeRedenen : Bool := false
  aanwezigeLeden : Nat
  deriving DecidableEq, Repr

/-- Art. 155c lid 2 en 5–8 met 155a lid 5: het verhoor verloopt volgens de regels. -/
@[artikel "155c" 2, artikel "155c" 5, artikel "155c" 6, artikel "155c" 7, artikel "155c" 8]
def Verhoor.inOrde (v : Verhoor) : Bool :=
  onderzoekscommissieBevoegd v.aanwezigeLeden && !v.gehoordeIsCommissielid && (!v.eedVerlangd || v.eedAfgelegd) &&
    (v.besloten || v.bekendgemaakt) && ((!v.besloten && !v.bijstandGeweigerd) || v.gewichtigeRedenen)

/-- Art. 155c lid 4: deskundigen werken onpartijdig en naar beste weten. -/
@[artikel "155c" 4]
def art155c_lid4_deskundigeVoldoet (onpartijdig naarBesteWeten : Bool) : Bool := onpartijdig && naarBesteWeten

/-- Art. 155c lid 9: een verklaring voor de commissie is geen bewijs in rechte, behalve bij toepassing van art. 207 lid 1 van het
Wetboek van Strafrecht (meineed). `vervolgdVoor`: de strafbepaling waarop de zaak rust; `none` buiten het strafrecht. -/
@[artikel "155c" 9]
def art155c_lid9_bewijs (vervolgdVoor : Option WetboekVanStrafrecht.Strafbepaling) : Bool :=
  vervolgdVoor == some WetboekVanStrafrecht.art207_lid1

/-- **Een bekentenis van omkoping voor de raadscommissie helpt de officier van justitie niet.** De verklaring telt wel om de meineed
in dat verhoor te bewijzen, niet om de omkoping zelf te bewijzen. -/
theorem art155c_lid9_omkoping : art155c_lid9_bewijs (some WetboekVanStrafrecht.art177_lid1) = false ∧
    art155c_lid9_bewijs (some WetboekVanStrafrecht.art207_lid1) = true ∧ art155c_lid9_bewijs none = false := by decide

/-- Een oproep, en het laten halen van wie niet komt (art. 155d). -/
@[artikel "155d"]
structure Oproep where
  schriftelijk : Bool
  /-- Lid 1: aangetekend, of uitgereikt tegen gedagtekend ontvangstbewijs. -/
  aangetekendOfOntvangstbewijs : Bool
  verschenen : Bool
  /-- Lid 2: het bevel is op dezelfde wijze meegedeeld, met een termijn om alsnog te komen; de laatste dag daarvan. -/
  bevelMetTermijn : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 155d lid 1 en 2: mag iemand op deze dag door de openbare macht worden gebracht? -/
@[artikel "155d" 1, artikel "155d" 2]
def Oproep.magWordenGebracht (o : Oproep) (verplicht : Bool) (dag : Dag) : Bool :=
  verplicht && o.schriftelijk && o.aangetekendOfOntvangstbewijs && !o.verschenen && o.bevelMetTermijn.any (· < dag)

/-- Een burger is niet verplicht te komen en kan dus ook niet worden gehaald. -/
theorem Oproep.burgerNooit (o : Oproep) (dag : Dag) : o.magWordenGebracht Onderzochte.burger.verplicht dag = false := rfl

/-- Art. 155f: het college zet het bedrag dat de raad raamt in de ontwerpbegroting; het mag er niet van afwijken. -/
@[artikel "155f"]
def art155f_inOntwerpbegroting (raming ontwerp : Nat) : Bool := raming == ontwerp

/-! ## Art. 155g en 155h: samen met andere raden -/

/-- Een onderzoek naar het bestuur van een gemeenschappelijke regeling (art. 155g). -/
@[artikel "155g"]
structure GemeenschappelijkOnderzoek where
  /-- Lid 1: wat de regeling heeft ingesteld. -/
  vorm : WetGemeenschappelijkeRegelingen.Vorm
  /-- Lid 1: wie aan de regeling deelnemen. -/
  deelnemers : WetGemeenschappelijkeRegelingen.Deelnemers
  /-- Lid 1: de vertegenwoordigende organen van alle deelnemers doen mee. -/
  alleRadenDoenMee : Bool
  /-- Lid 1: een van hen stelde het voor. -/
  voorgesteld : Bool
  /-- Lid 2: een raad of provinciale staten hebben de regeling zelf (mede) getroffen. -/
  regelingDoorRaadOfStaten : Bool
  /-- Lid 3. -/
  onderwerpEnToelichting : Bool
  /-- Lid 4: per lid of hij in een van de deelnemende raden of staten zit. -/
  leden : List Bool
  /-- Lid 5: evenwichtige vertegenwoordiging, hier van gemeenten en provincies in plaats van fracties. -/
  evenwichtigNaarDeelnemer : Bool
  /-- Lid 6: de regeling gaat over het onderzoek en de ambtelijke bijstand. -/
  regelingVolledig : Bool
  deriving DecidableEq, Repr

/-- Art. 155g lid 1: het soort regeling dat kan worden onderzocht: van gemeenten (art. 1), of van gemeenten en provincies (art. 51 Wet gemeenschappelijke
regelingen), met een eigen bestuur. -/
@[artikel "155g" 1]
def GemeenschappelijkOnderzoek.onderzoekbaar (o : GemeenschappelijkOnderzoek) : Bool :=
  o.vorm.eigenBestuur && (o.deelnemers.hoofdstuk == some .gemeenten || o.deelnemers.hoofdstuk == some .gemeentenProvincies)

/-- Art. 155g lid 1–6: is het onderzoek mogelijk en goed ingesteld? Bij een regeling die de raden zelf troffen, is dit onderzoek
uitgesloten. -/
@[artikel "155g" 1, artikel "155g" 2, artikel "155g" 3, artikel "155g" 4, artikel "155g" 5, artikel "155g" 6]
def GemeenschappelijkOnderzoek.goedIngesteld (o : GemeenschappelijkOnderzoek) : Bool :=
  o.onderzoekbaar && o.alleRadenDoenMee && o.voorgesteld && !o.regelingDoorRaadOfStaten && o.onderwerpEnToelichting && decide (3 ≤ o.leden.length) &&
    o.leden.all id && o.evenwichtigNaarDeelnemer && o.regelingVolledig

/-- **Doet er een waterschap mee, dan hebben de raden geen gezamenlijk onderzoeksrecht**, en ook niet naar een centrumgemeente. -/
theorem GemeenschappelijkOnderzoek.waterschap (o : GemeenschappelijkOnderzoek) (h : 0 < o.deelnemers.waterschappen ∨ o.vorm = .centrum) : o.goedIngesteld = false := by
  have : o.onderzoekbaar = false := by
    rcases h with h | h
    · unfold onderzoekbaar WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk
      by_cases hg : 0 < o.deelnemers.gemeenten <;> by_cases hp : 0 < o.deelnemers.provincies <;> by_cases hb : 0 < o.deelnemers.caribisch <;> by_cases h2 : 2 ≤ o.deelnemers.waterschappen <;> simp_all <;> decide
    · simp [onderzoekbaar, h, WetGemeenschappelijkeRegelingen.Vorm.eigenBestuur]
  simp [goedIngesteld, this]

/-- Een onderzoek naar een openbaar lichaam van drie gemeenten, met elke eis een keer weggelaten. -/
theorem GemeenschappelijkOnderzoek.elkeEis : let o : GemeenschappelijkOnderzoek := ⟨.openbaarLichaam, { gemeenten := 3 }, true, true, false, true, [true, true, true], true, true⟩
    o.goedIngesteld = true ∧ { o with alleRadenDoenMee := false }.goedIngesteld = false ∧ { o with voorgesteld := false }.goedIngesteld = false ∧
    { o with regelingDoorRaadOfStaten := true }.goedIngesteld = false ∧ { o with onderwerpEnToelichting := false }.goedIngesteld = false ∧ { o with leden := [true, true] }.goedIngesteld = false ∧
    { o with leden := [true, true, false] }.goedIngesteld = false ∧ { o with evenwichtigNaarDeelnemer := false }.goedIngesteld = false ∧ { o with regelingVolledig := false }.goedIngesteld = false := by decide


/-- Art. 155g lid 11: dezelfde artikelen van de Wgr als in art. 81l gelden niet; de rest alleen voor zover de aard van de taak het
toelaat. -/
@[artikel "155g" 11]
def art155g_lid11_wgrGeldt (uitgezonderd aardVerzetZich : Bool) : Bool := !uitgezonderd && !aardVerzetZich

/-- Wie bij een gemeenschappelijk onderzoek extra verplicht is (art. 155h onder b en c). -/
@[artikel "155h"]
inductive ExtraOnderzochte where
  /-- Onder b: commissieleden en ambtenaren van het openbaar lichaam of de bedrijfsvoeringsorganisatie. -/
  | vanSamenwerkingsverband
  /-- Onder c: statenleden, commissaris, gedeputeerden, rekenkamer, commissies en ambtenaren van de provincie. -/
  | vanProvincie
  deriving DecidableEq, Repr

/-- Art. 155h onder b en c: provinciale personen zijn alleen verplicht als een provincie deelneemt: een regeling van hoofdstuk IV Wet gemeenschappelijke
regelingen. -/
@[artikel "155h"]
def ExtraOnderzochte.verplicht (h : WetGemeenschappelijkeRegelingen.Hoofdstuk) : ExtraOnderzochte → Bool
  | .vanSamenwerkingsverband => true
  | .vanProvincie => h == .gemeentenProvincies

vereist WetGemeenschappelijkeRegelingen art "24" voor ExtraOnderzochte.verplicht omdat "commissies van het algemeen bestuur"
vereist WetGemeenschappelijkeRegelingen art "25" voor ExtraOnderzochte.verplicht omdat "bestuurscommissies"

end Wetgeving.Gemeentewet
