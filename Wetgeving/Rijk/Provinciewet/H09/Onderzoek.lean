import Wetgeving.Rijk.Gemeentewet.H09.Onderzoek
import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding

/-!
# Provinciewet, hoofdstuk IX: vragen, interpellatie en onderzoek (art. 151–151h)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 151: een vraag stellen kan elk statenlid; een interpellatie over een onderwerp buiten de agenda alleen met verlof van provinciale staten. -/
@[artikel "151" 1, artikel "151" 2]
def art151_toegestaan : Gemeentewet.Raadsvraag → Bool
  | .vraag => true
  | .interpellatie opAgenda verlofStaten => verlofStaten && !opAgenda

/-! ## Art. 151a: het onderzoek -/

/-- Art. 151a lid 1–4 en 8: het onderzoek is goed ingesteld: op voorstel van een statenlid, met omschrijving en toelichting, na een verordening die ook de ambtelijke bijstand regelt, door een evenwichtige commissie van ten
minste drie statenleden. -/
@[artikel "151a" 1, artikel "151a" 2, artikel "151a" 3, artikel "151a" 4, artikel "151a" 8]
def art151a_goedIngesteld (o : Gemeentewet.Raadsonderzoek) : Bool :=
  decide (0 < o.voorstellers) && o.onderwerpOmschreven && o.toelichting && o.verordeningMetBijstand && (decide (3 ≤ o.leden.length) && o.leden.all id && o.evenwichtig)

/-- Art. 151a lid 5 en 151g lid 8: de commissie kan haar bevoegdheden alleen met drie aanwezige leden gebruiken. -/
@[artikel "151a" 5, artikel "151g" 8]
def onderzoekscommissieBevoegd (aanwezig : Nat) : Bool := decide (3 ≤ aanwezig)

/-- Art. 151a lid 6 en 151g lid 9: het onderzoek loopt door als provinciale staten aftreden. -/
@[artikel "151a" 6, artikel "151g" 9]
def onderzoekLooptDoor (_statenAfgetreden : Bool) : Bool := true

/-- Art. 151a lid 4 en 151g lid 5 en 7: geldt deze regel overeenkomstig voor de commissie? Voor de gemeenschappelijke commissie noemt lid 7 art. 22 en "91, eerste lid", dat is vervallen. Interpretatiekeuze, als bij de Gemeentewet:
letterlijk, dus zij kan geen geheimhouding opleggen. -/
@[artikel "151a" 4, artikel "151g" 5, artikel "151g" 7]
def onderzoeksregelGeldt (gemeenschappelijk : Bool) : Gemeentewet.Onderzoeksregel → Bool
  | .onschendbaarheid => true
  | .evenwichtigeSamenstelling => true
  | .geheimhoudingBeslotenVergadering => !gemeenschappelijk
  | .geheimhoudingOpleggen => !gemeenschappelijk
  | .geheimVerstrekken => false

/-- Art. 151a lid 7 en 151g lid 10 met art. 19 Bekendmakingswet: alle besluiten over het onderzoek zijn raadpleegbaar. -/
@[artikel "151a" 7, artikel "151g" 10]
def onderzoeksbesluitenRaadpleegbaar (besluiten : List Bekendmakingswet.Beschikbaarstelling) : Bool := besluiten.all (·.voldoet)

/-! ## Art. 151b–151f: meewerken, horen en weigeren -/

/-- Wie bij het onderzoek betrokken kan zijn (art. 151b lid 1), ook na afloop van de functie. -/
@[artikel "151b" 1, artikel "151c" 1, artikel "151e" 3]
inductive Onderzochte where
  | statenlid | commissaris | gedeputeerde | rekenkamerlid
  | commissielid (van : Insteller)
  /-- In dienst van de provincie of uit anderen hoofde aan het provinciebestuur ondergeschikt. -/
  | ambtenaar
  | burger
  deriving DecidableEq, Repr

/-- Art. 151b lid 1 en 151c lid 1 en 3: is deze persoon verplicht stukken te geven, te verschijnen en te getuigen? -/
@[artikel "151b" 1, artikel "151c" 1, artikel "151c" 3]
def Onderzochte.verplicht : Onderzochte → Bool
  | .statenlid | .commissaris | .gedeputeerde | .rekenkamerlid | .commissielid _ | .ambtenaar => true
  | .burger => false

/-- Art. 151b lid 3: alle gevorderde medewerking is alleen de plicht van ambtenaren die nog in dienst zijn. -/
@[artikel "151b" 3]
def Onderzochte.alleMedewerking (o : Onderzochte) (nogInDienst : Bool) : Bool := nogInDienst && o == .ambtenaar

/-- Art. 151e lid 3: wie zich op het openbaar belang kan beroepen: de kant van het bestuur. -/
@[artikel "151e" 3]
def Onderzochte.kanOpenbaarBelangInroepen : Onderzochte → Bool
  | .commissaris | .gedeputeerde | .ambtenaar | .commissielid .gedeputeerdeStaten => true
  | .statenlid | .rekenkamerlid | .burger | .commissielid .staten => false

/-- Art. 151b lid 2 en 151e lid 1–4: mag deze persoon weigeren? Wie niet verplicht is; bij onevenredige schade voor beroep of onderneming; bij een beroepsgeheim; als de minister geen toestemming gaf voor stukken van de EU of het
Rijk; en bij strijd met het openbaar belang, tenzij de gevraagde bevestiging uitblijft. -/
@[artikel "151b" 2, artikel "151e" 1, artikel "151e" 2, artikel "151e" 3, artikel "151e" 4]
def weigeringGerechtvaardigd (w : Gemeentewet.Weigering) (o : Onderzochte) : Bool :=
  !o.verplicht || (w.onevenredigeSchadeBeroepOfOnderneming || w.beroepsgeheim || w.schadeEuOfStaat == some false || (w.openbaarBelang && w.bevestiging != some false && o.kanOpenbaarBelangInroepen))

/-- **Een gedeputeerde kan zwijgen om het openbaar belang, een statenlid niet**, en ook een gedeputeerde niet als zijn college hem niet steunt. Een inwoner hoeft nooit te komen. -/
theorem weigering_wie : weigeringGerechtvaardigd { openbaarBelang := true } .gedeputeerde = true ∧ weigeringGerechtvaardigd { openbaarBelang := true } .statenlid = false ∧
    weigeringGerechtvaardigd { openbaarBelang := true, bevestiging := some false } .gedeputeerde = false ∧ weigeringGerechtvaardigd {} .gedeputeerde = false ∧ weigeringGerechtvaardigd {} .burger = true ∧
    [Onderzochte.ambtenaar, .gedeputeerde].map (·.alleMedewerking true) = [true, false] ∧ Onderzochte.ambtenaar.alleMedewerking false = false := by decide

/-- Art. 151e lid 4: wie het beroep op het openbaar belang bevestigt: gedeputeerde staten, of de commissaris over zijn eigen bestuur. -/
@[artikel "151e" 4]
def art151e_lid4_bevestiger (overBestuurVanCommissaris : Bool) : Orgaan := if overBestuurVanCommissaris then .commissaris else .gedeputeerdeStaten

/-- Art. 151c lid 2 en 5–8: het verhoor verloopt volgens de regels: drie leden aanwezig, geen commissielid gehoord, een verlangde eed afgelegd, tijdig bekendgemaakt als het openbaar is, en beslotenheid of weigering van bijstand
alleen om gewichtige redenen. -/
@[artikel "151c" 2, artikel "151c" 5, artikel "151c" 6, artikel "151c" 7, artikel "151c" 8]
def art151c_verhoorInOrde (v : Gemeentewet.Verhoor) : Bool :=
  onderzoekscommissieBevoegd v.aanwezigeLeden && !v.gehoordeIsCommissielid && (v.eedAfgelegd || !v.eedVerlangd) && (v.bekendgemaakt || v.besloten) && (v.gewichtigeRedenen || !(v.besloten || v.bijstandGeweigerd))

/-- Art. 151c lid 4: deskundigen werken onpartijdig en naar beste weten. -/
@[artikel "151c" 4]
def art151c_lid4_deskundigeVoldoet (onpartijdig naarBesteWeten : Bool) : Bool := onpartijdig && naarBesteWeten

/-- Art. 151c lid 9: een verklaring voor de commissie is geen bewijs in rechte, behalve bij meineed (art. 207 lid 1 Wetboek van Strafrecht). -/
@[artikel "151c" 9]
def art151c_lid9_bewijs : Option WetboekVanStrafrecht.Strafbepaling → Bool
  | none => false
  | some bepaling => bepaling == WetboekVanStrafrecht.art207_lid1

/-- Een bekentenis van omkoping voor de onderzoekscommissie is geen bewijs in de strafzaak over die omkoping, wel in die over meineed. -/
theorem art151c_lid9_omkoping : art151c_lid9_bewijs (some WetboekVanStrafrecht.art177_lid1) = false ∧ art151c_lid9_bewijs (some WetboekVanStrafrecht.art207_lid1) = true ∧ art151c_lid9_bewijs none = false := by decide

/-- Art. 151d: mag wie niet kwam door de openbare macht worden gebracht? Na een schriftelijke, aangetekende of tegen ontvangstbewijs uitgereikte oproep, en als de termijn uit het bevel voorbij is. -/
@[artikel "151d" 1, artikel "151d" 2]
def art151d_magWordenGebracht (o : Gemeentewet.Oproep) (verplicht : Bool) (dag : Dag) : Bool :=
  verplicht && !o.verschenen && (o.schriftelijk && o.aangetekendOfOntvangstbewijs) && o.bevelMetTermijn.any (· < dag)

/-- Art. 151f: gedeputeerde staten nemen het bedrag dat provinciale staten ramen op in de ontwerpbegroting. -/
@[artikel "151f"]
def art151f_inOntwerpbegroting (raming ontwerp : Nat) : Bool := ontwerp == raming

/-! ## Art. 151g en 151h: samen met andere staten of raden -/

/-- Art. 151g lid 1: welke regeling kan worden onderzocht: van provincies (art. 41) of van gemeenten en provincies (art. 51 Wet gemeenschappelijke regelingen), met een eigen bestuur. -/
@[artikel "151g" 1]
def art151g_onderzoekbaar (o : Gemeentewet.GemeenschappelijkOnderzoek) : Bool :=
  o.vorm.eigenBestuur && (o.deelnemers.hoofdstuk == some .provincies || o.deelnemers.hoofdstuk == some .gemeentenProvincies)

/-- Art. 151g lid 1–6: is het gezamenlijke onderzoek mogelijk en goed ingesteld? Niet als provinciale staten of raden de regeling zelf mee troffen. -/
@[artikel "151g" 1, artikel "151g" 2, artikel "151g" 3, artikel "151g" 4, artikel "151g" 5, artikel "151g" 6]
def art151g_goedIngesteld (o : Gemeentewet.GemeenschappelijkOnderzoek) : Bool :=
  art151g_onderzoekbaar o && !o.regelingDoorRaadOfStaten && o.alleRadenDoenMee && o.voorgesteld && o.onderwerpEnToelichting && (decide (3 ≤ o.leden.length) && o.leden.all id) && o.evenwichtigNaarDeelnemer &&
    o.regelingVolledig

/-- Een onderzoek naar een openbaar lichaam van drie provincies, met elke eis een keer weggelaten. **Doet er een waterschap mee, dan is er geen gezamenlijk onderzoeksrecht.** -/
theorem art151g_elkeEis : let o : Gemeentewet.GemeenschappelijkOnderzoek := ⟨.openbaarLichaam, { provincies := 3 }, true, true, false, true, [true, true, true], true, true⟩
    art151g_goedIngesteld o = true ∧ art151g_goedIngesteld { o with deelnemers := { provincies := 1, gemeenten := 1 } } = true ∧ art151g_goedIngesteld { o with deelnemers := { provincies := 1, waterschappen := 1 } } = false ∧
    art151g_goedIngesteld { o with deelnemers := { gemeenten := 3 } } = false ∧ art151g_goedIngesteld { o with vorm := .centrum } = false ∧ art151g_goedIngesteld { o with alleRadenDoenMee := false } = false ∧
    art151g_goedIngesteld { o with voorgesteld := false } = false ∧ art151g_goedIngesteld { o with regelingDoorRaadOfStaten := true } = false ∧ art151g_goedIngesteld { o with onderwerpEnToelichting := false } = false ∧
    art151g_goedIngesteld { o with leden := [true, true] } = false ∧ art151g_goedIngesteld { o with leden := [true, true, false] } = false ∧ art151g_goedIngesteld { o with evenwichtigNaarDeelnemer := false } = false ∧
    art151g_goedIngesteld { o with regelingVolledig := false } = false := by decide

/-- Art. 151g lid 11: de artikelen van de Wet gemeenschappelijke regelingen die niet gelden, met de leden. Een lege lijst is het hele artikel. -/
@[artikel "151g" 11]
def art151g_nietVanToepassing : List (String × List Nat) :=
  [("10", [2, 3, 5, 6, 7, 8]), ("10a", []), ("11", []), ("15", []), ("16", []), ("17", []), ("20", [3]), ("21", []), ("22", []), ("23", []), ("30", []), ("43", []), ("54", [])]

/-- Art. 151g lid 11: de overige bepalingen van die wet gelden alleen voor zover de aard van de taak het toelaat. -/
@[artikel "151g" 11]
def art151g_wgrGeldt (artikel : String) (lid : Nat) (aardVerzetZich : Bool) : Bool :=
  !art151g_nietVanToepassing.any (fun (a, leden) => a == artikel && (leden.isEmpty || leden.contains lid)) && !aardVerzetZich

/-- **Art. 11a ontbreekt in lid 11.** Bij een gemeenschappelijke rekenkamer (art. 79l), en in art. 155g Gemeentewet, is dat artikel wel uitgezonderd. Daardoor zou de regeling voor een onderzoekscommissie een bepaling over evaluatie moeten
bevatten. -/
theorem art151g_11aOntbreekt : art151g_wgrGeldt "11a" 1 false = true ∧ art151g_wgrGeldt "16" 1 false = false ∧ art151g_wgrGeldt "10" 4 false = true ∧ art151g_wgrGeldt "10" 5 false = false ∧ art151g_wgrGeldt "11a" 1 true = false := by decide

/-- Wie bij een gemeenschappelijk onderzoek extra verplicht is (art. 151h onder b en c). -/
@[artikel "151h"]
inductive ExtraOnderzochte where
  /-- Onder b: commissieleden en ambtenaren van het openbaar lichaam of de bedrijfsvoeringsorganisatie. -/
  | vanSamenwerkingsverband
  /-- Onder c: raadsleden, burgemeester, wethouders, rekenkamer, commissies en ambtenaren van de gemeente. -/
  | vanGemeente
  deriving DecidableEq, Repr

/-- Art. 151h onder b en c: mensen van een gemeente zijn alleen verplicht bij een regeling van gemeenten met provincies (art. 51). -/
@[artikel "151h"]
def ExtraOnderzochte.verplicht (h : WetGemeenschappelijkeRegelingen.Hoofdstuk) : ExtraOnderzochte → Bool
  | .vanSamenwerkingsverband => true
  | .vanGemeente => h == .gemeentenProvincies

/-- Bij een onderzoek van provincies alleen hoeft een wethouder niet te komen; doet zijn gemeente mee, dan wel. Omgekeerd geldt hetzelfde voor een gedeputeerde in een onderzoek van raden. -/
theorem extraOnderzochte_gemeente (h : WetGemeenschappelijkeRegelingen.Hoofdstuk) : ExtraOnderzochte.vanGemeente.verplicht .provincies = false ∧ ExtraOnderzochte.vanGemeente.verplicht .gemeentenProvincies = true ∧
    ExtraOnderzochte.vanSamenwerkingsverband.verplicht h = true ∧ ExtraOnderzochte.vanGemeente.verplicht h = Gemeentewet.ExtraOnderzochte.vanProvincie.verplicht h := ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.Provinciewet
