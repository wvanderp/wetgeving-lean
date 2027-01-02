import Basis.Terugrekenen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek3.BuitenlandseBeslissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden

/-!
# Burgerlijk Wetboek Boek 1, titel 4: latere vermeldingen, buitenlandse akten, geslacht en de Commissie van advies (art. 1:20–1:21 en 1:25–1:29f)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De maatstaf bij adoptie door wie het kind na een wijziging van het geslacht zelf verwekte (art. 1:28c lid 3, tweede zin) staat in `Boek1/Adoptie.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Vreemdelingenwet2000 (Verblijf art8_gronden)
open WetOpDeRechterlijkeIndeling (Gemeente Rechtbank)

/-- Een akte of uitspraak die buiten Nederland is opgemaakt of gedaan. -/
@[artikel "1:20b" 1, artikel "1:25" 1, artikel "1:25g" 1, artikel "1:26" 1]
structure Buitenlandsstuk where
  volgensPlaatselijkeVoorschriften : Bool := true
  bevoegdeInstantie : Bool := true
  deriving DecidableEq, Repr

/-- "Overeenkomstig de plaatselijke voorschriften door een bevoegde instantie" opgemaakt of gedaan. -/
@[artikel "1:20b" 1, artikel "1:25" 1, artikel "1:25" 2, artikel "1:25g" 1, artikel "1:26" 1]
def Buitenlandsstuk.geldig (s : Buitenlandsstuk) : Bool := s.volgensPlaatselijkeVoorschriften && s.bevoegdeInstantie

/-- Waarom de ambtenaar iets vermeldt of inschrijft. -/
@[artikel "1:20b" 1, artikel "1:25" 1, artikel "1:25" 3, artikel "1:25" 5]
inductive Inschrijfaanleiding where
  | bevelOpenbaarMinisterie
  | verzoekBelanghebbende
  | ambtshalve
  /-- De rechtbank gelast het: bij een adoptie (art. 1:25 lid 5 en 1:25g lid 2), bij een wijziging van voornamen (art. 1:4 lid 4), of bij haar beschikking over een buitenlandse akte (art. 1:26b en 1:27a). -/
  | lastRechtbank
  /-- Een verzoek van iemand zonder belang. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:20b lid 2 en 1:25 lid 8: na een vermelding of inschrijving die "ambtshalve" is gedaan, krijgen "de persoon of personen op wie de akte betrekking heeft" (`betrokkenen`) een afschrift. -/
@[artikel "1:20b" 2, artikel "1:25" 8]
def Inschrijfaanleiding.afschriftAan (a : Inschrijfaanleiding) (betrokkenen : List Nat) : List Nat := if a == .ambtshalve then betrokkenen else []

/-- **Wie niets heeft gevraagd, hoort dat zijn akte is veranderd; wie erom vroeg, krijgt geen afschrift toegestuurd.** Iedereen op wie de akte betrekking heeft, krijgt het. -/
theorem art1_20b_lid2_afschrift (a : Inschrijfaanleiding) (p : Nat) (ps : List Nat) : p ∈ a.afschriftAan (p :: ps) ↔ a = .ambtshalve := by
  cases a <;> simp [Inschrijfaanleiding.afschriftAan]

/-! ## Latere vermeldingen (art. 1:20–1:20g) -/

/-- Wat aan een bestaande akte wordt toegevoegd. -/
@[artikel "1:20" 1, artikel "1:20" 2]
inductive LatereVermelding where
  | naamskeuze
  | erkenning
  | ontkenningDoorMoeder
  /-- Bij besluit, optie of naturalisatie, of door intrekking daarvan. -/
  | naamswijzigingBijBesluit
  /-- De naam die iemand volgens het recht van zijn andere nationaliteit voert. -/
  | afwijkendeNaamAndereNationaliteit
  | geslachtswijziging
  /-- Lid 1 onder a: een uitspraak over naam, adoptie, erkenning, ouderschap of ontkenning, of de vernietiging daarvan. -/
  | uitspraakNaamOfAfstamming
  /-- Lid 1 onder b: van een huwelijk of geregistreerd partnerschap, of de vernietiging van zo'n uitspraak. -/
  | nietigverklaring
  | beeindigingPartnerschap
  | omzetting
  /-- Lid 2: echtscheiding, ontbinding van een partnerschap of na scheiding van tafel en bed, of de vernietiging van zo'n uitspraak. -/
  | echtscheidingOfOntbinding
  deriving DecidableEq, Repr

/-- Aan welke akte (art. 1:20a). -/
@[artikel "1:20a" 1, artikel "1:20a" 2]
inductive Moederakte where
  | geboorteakte
  | huwelijksOfPartnerschapsakte
  deriving DecidableEq, Repr

/-- Art. 1:20a lid 1 en 2: aan welke akten de vermelding komt. Lid 1: aan de geboorteakte, "met uitzondering van de vermeldingen bedoeld in het eerste lid, onder b", de beëindiging van een partnerschap
en de omzetting. Lid 2 noemt voor de huwelijks- of partnerschapsakte die drie en ook art. 1:20 lid 2. Gekozen lezing: letterlijk. De uitzondering van lid 1 noemt art. 1:20 lid 2 niet, dus een
echtscheiding komt aan beide akten. Andere lezing: lid 2 regelt de echtscheiding uitputtend, en zij komt alleen aan de huwelijksakte. -/
@[artikel "1:20a" 1, artikel "1:20a" 2]
def LatereVermelding.akten : LatereVermelding → List Moederakte
  | .nietigverklaring | .beeindigingPartnerschap | .omzetting => [.huwelijksOfPartnerschapsakte]
  | .echtscheidingOfOntbinding => [.geboorteakte, .huwelijksOfPartnerschapsakte]
  | _ => [.geboorteakte]

/-- **Letterlijk komt een echtscheiding ook in de geboorteakte, maar een nietigverklaring niet**: alleen bij een vermelding van art. 1:20 lid 2 gelden lid 1 en lid 2 van art. 1:20a allebei. -/
theorem art1_20a_echtscheiding (v : LatereVermelding) : (v.akten.contains .geboorteakte = true ∧ v.akten.contains .huwelijksOfPartnerschapsakte = true) ↔ v = .echtscheidingOfOntbinding := by
  cases v <;> decide

/-- Art. 1:20 lid 1 en 2: is de uitspraak zover? De dagtekening is "ten minste drie maanden oud" (lid 1), of zij is in kracht van gewijsde gegaan (lid 2). Een vermelding van iets anders dan een
uitspraak kent deze eis niet. -/
@[artikel "1:20" 1, artikel "1:20" 2]
def LatereVermelding.uitspraakRijp (v : LatereVermelding) (uitspraak op : Dag) (krachtVanGewijsde : Bool) : Bool :=
  match v with
  | .uitspraakNaamOfAfstamming | .nietigverklaring => decide (Kalender.maandenLater uitspraak 3 ≤ op)
  | .echtscheidingOfOntbinding => krachtVanGewijsde
  | _ => true

/-- **Een nietigverklaring wordt na drie maanden vermeld, ook als er nog een rechtsmiddel loopt**; voor een echtscheiding vraagt lid 2 wel dat de
uitspraak onherroepelijk is. De drie maanden zijn de gewone beroepstermijn, maar lid 1 kijkt niet of die is benut. -/
theorem art1_20_nietigverklaringZonderGewijsde (d : Dag) :
    LatereVermelding.nietigverklaring.uitspraakRijp d (Kalender.maandenLater d 3) false = true ∧
      LatereVermelding.echtscheidingOfOntbinding.uitspraakRijp d (Kalender.maandenLater d 3) false = false := by
  simp [LatereVermelding.uitspraakRijp]

/-- Art. 1:20 lid 1 onder b en lid 2: alleen "tussen echtelieden of geregistreerde partners wier huwelijksakte [...] in de Nederlandse registers van de burgerlijke stand is opgenomen". -/
@[artikel "1:20" 1, artikel "1:20" 2]
def LatereVermelding.eistRelatieakte (v : LatereVermelding) : Bool := v == .nietigverklaring || v == .echtscheidingOfOntbinding

/-- **Een naamskeuze, een erkenning of een besluit wordt meteen vermeld**: alleen een uitspraak moet drie maanden oud of onherroepelijk zijn. Een huwelijksakte in Nederland is alleen nodig als het huwelijk
zelf nietig is verklaard of is ontbonden. -/
theorem art1_20_zonderWachten (v : LatereVermelding) (d op : Dag) :
    ((∀ x y, v.uitspraakRijp x y false = true) ↔ v ∉ [.uitspraakNaamOfAfstamming, .nietigverklaring, .echtscheidingOfOntbinding]) ∧
      (v ∉ [.uitspraakNaamOfAfstamming, .nietigverklaring, .echtscheidingOfOntbinding] → v.uitspraakRijp d op false = true) ∧
      (v.eistRelatieakte = true ↔ v = .nietigverklaring ∨ v = .echtscheidingOfOntbinding) := by
  have h : ¬ ∀ x y : Dag, Kalender.maandenLater x 3 ≤ y := fun h => absurd (h 0 0) (by decide)
  cases v <;> simp [LatereVermelding.uitspraakRijp, LatereVermelding.eistRelatieakte] <;> exact Classical.not_forall.mp h |>.imp fun _ => by simp

/-- Art. 1:20 en 1:20a: aan welke akten de ambtenaar op een dag de vermelding toevoegt: alleen aan een akte die in een Nederlands register staat (`inNederland`), want hij voegt toe aan "de onder hem
berustende akten". Of de stukken in orde zijn, zegt `art1_20c_magVermelden`. -/
@[artikel "1:20" 1, artikel "1:20" 2, artikel "1:20a" 1, artikel "1:20a" 2]
def LatereVermelding.toevoegenAan (v : LatereVermelding) (uitspraak op : Dag) (krachtVanGewijsde : Bool) (inNederland : Moederakte → Bool) : List Moederakte :=
  if v.uitspraakRijp uitspraak op krachtVanGewijsde && (!v.eistRelatieakte || inNederland .huwelijksOfPartnerschapsakte) then v.akten.filter inNederland else []

/-- **Van de scheiding van een huwelijk dat hier niet is ingeschreven, komt niets in de geboorteakte**, ook niet als die wel in Nederland staat. -/
theorem art1_20_zonderHuwelijksakte (v : LatereVermelding) (h : v.eistRelatieakte = true) (d op : Dag) (g : Bool) (f : Moederakte → Bool)
    (n : f .huwelijksOfPartnerschapsakte = false) : v.toevoegenAan d op g f = [] := by
  simp [LatereVermelding.toevoegenAan, h, n]

/-- Een kind van de betrokkene. -/
@[artikel "1:20a" 1, artikel "1:20a" 3, artikel "1:20b" 1]
structure Naamkind where
  /-- Een nummer voor het kind. -/
  kind : Nat
  /-- De wijziging of vaststelling van de geslachtsnaam "strekt zich tot hem uit", of zijn naam verandert "eveneens". -/
  naamVerandertMee : Bool
  /-- Zijn geboorteakte staat in een Nederlands register; alleen aan "de onder hem berustende akten" voegt de ambtenaar iets toe (art. 1:20 lid 1). -/
  akteInNederland : Bool := true
  deriving DecidableEq, Repr

/-- De kinderen van wie de naam meeverandert en van wie de geboorteakte in Nederland staat. -/
@[artikel "1:20a" 1, artikel "1:20a" 3, artikel "1:20b" 1]
def meeveranderend (ks : List Naamkind) : List Nat := (ks.filter fun k => k.naamVerandertMee && k.akteInNederland).map (·.kind)

/-- Art. 1:20a lid 1, tweede zin: van een wijziging of vaststelling "van de geslachtsnaam" komt ook een vermelding in de geboorteakten van de kinderen, "voor zover" zij zich tot hen uitstrekt. -/
@[artikel "1:20a" 1]
def art1_20a_lid1_kinderen (betreftGeslachtsnaam : Bool) (ks : List Naamkind) : List Nat := if betreftGeslachtsnaam then meeveranderend ks else []

/-- Een akte waarin een naamsverandering door huwelijk of scheiding komt. -/
@[artikel "1:20a" 3]
inductive Naamvermeldakte where
  | huwelijksakte
  | geboorteakteBetrokkene
  | geboorteakteKind (kind : Nat)
  deriving DecidableEq, Repr

/-- Art. 1:20a lid 3: verandert iemands geslachtsnaam "als gevolg van het huwelijk of van de echtscheiding", dan komt dat in de huwelijksakte, "voor zover zij niet in de huwelijksakte is vermeld", en
"tevens" in zijn geboorteakte en in die van de kinderen van wie de naam meeverandert. Alleen akten in een Nederlands register (`inNederland`) kan de ambtenaar aanvullen. -/
@[artikel "1:20a" 3]
def art1_20a_lid3_akten (doorHuwelijkOfEchtscheiding alInHuwelijksakte : Bool) (inNederland : Moederakte → Bool) (ks : List Naamkind) : List Naamvermeldakte :=
  if doorHuwelijkOfEchtscheiding then
    (if !alInHuwelijksakte && inNederland .huwelijksOfPartnerschapsakte then [.huwelijksakte] else []) ++ (if inNederland .geboorteakte then [.geboorteakteBetrokkene] else []) ++
      (meeveranderend ks).map .geboorteakteKind
  else []

/-- **Verandert iemands naam door een scheiding, dan komt dat altijd in zijn eigen geboorteakte als die in Nederland staat, ook als hij geen kinderen heeft.** De huwelijksakte wordt alleen aangevuld als
zij in Nederland staat en de naam er nog niet in staat, en de akte van een kind alleen als zijn naam meeverandert en die akte hier staat. -/
theorem art1_20a_lid3_welkeAkten (b : Bool) (f : Moederakte → Bool) (ks : List Naamkind) (k : Nat) :
    (.geboorteakteBetrokkene ∈ art1_20a_lid3_akten true b f ks ↔ f .geboorteakte = true) ∧
      (.huwelijksakte ∈ art1_20a_lid3_akten true b f ks ↔ b = false ∧ f .huwelijksOfPartnerschapsakte = true) ∧
      (.geboorteakteKind k ∈ art1_20a_lid3_akten true b f ks ↔ ⟨k, true, true⟩ ∈ ks) ∧ art1_20a_lid3_akten false b f ks = [] := by
  have h : k ∈ meeveranderend ks ↔ ⟨k, true, true⟩ ∈ ks := by
    simp only [meeveranderend, List.mem_map, List.mem_filter]
    exact ⟨fun ⟨⟨_, _, _⟩, ⟨hm, ht⟩, hk⟩ => by simp_all, fun hm => ⟨_, ⟨hm, rfl⟩, rfl⟩⟩
  refine ⟨?_, ?_, ?_, rfl⟩ <;> cases b <;> cases hg : f .geboorteakte <;> cases hh : f .huwelijksOfPartnerschapsakte <;> simp [art1_20a_lid3_akten, h, hg, hh]

/-- Art. 1:20c: "De artikelen 18 en 18c zijn van overeenkomstige toepassing." De ambtenaar kijkt de gegevens na en weigert de vermelding als een gevraagd stuk ontbreekt of ongenoegzaam is, of als de
openbare orde zich verzet. -/
@[artikel "1:20c", artikel "1:18" 2, artikel "1:18c" 1, artikel "1:18c" 2]
def art1_20c_magVermelden (nagekeken : Standverificatie) (gevraagd : List Bescheidstatus) (strijdMetOpenbareOrde : Bool) : Bool :=
  art1_18_magOpmaken nagekeken (art1_18c_weigeringen 0 [] gevraagd strijdMetOpenbareOrde)

/-- Art. 1:20c met 1:18c lid 3: klopt de mededeling over een geweigerde latere vermelding? Schriftelijk, met de redenen en de weg naar de rechter, en in afschrift naar de Immigratie- en
Naturalisatiedienst. Is er niets geweigerd, dan is geen mededeling nodig. -/
@[artikel "1:20c", artikel "1:18c" 3]
def art1_20c_mededeling (m : Weigeringsmededeling) (gevraagd : List Bescheidstatus) (strijdMetOpenbareOrde : Bool) : Bool :=
  m.voldoet (art1_18c_weigeringen 0 [] gevraagd strijdMetOpenbareOrde)

/-- **Een latere vermelding mondeling weigeren kan niet**: zonder schriftelijke mededeling is het alleen goed als er niets te weigeren viel. Ook een brief die de Immigratie- en Naturalisatiedienst niet
krijgt, is niet genoeg. -/
theorem art1_20c_nietMondeling (v : Standverificatie) (n : v.gedaan = true) (m : Weigeringsmededeling) (g : List Bescheidstatus) (s : Bool)
    (h : m.schriftelijk = false ∨ m.aan.contains .immigratiedienst = false) : art1_20c_mededeling m g s = art1_20c_magVermelden v g s := by
  have r : (art1_18c_weigeringen 0 [] g s).filter (·.mededelingNodig) = art1_18c_weigeringen 0 [] g s := by
    simp only [art1_18c_weigeringen, List.any_nil, List.all_nil]
    cases g.contains .nietOvergelegd <;> cases g.contains (.overgelegd false) <;> cases s <;> rfl
  simp only [art1_20c_mededeling, art1_20c_magVermelden, Weigeringsmededeling.voldoet, art1_18_magOpmaken, n, r]
  rcases h with h | h <;> simp only [h, List.all_cons, Bool.false_and, Bool.and_false, Bool.or_false, Bool.true_and]

/-- Art. 1:20b lid 1, eerste zin: van een buitenlandse akte of uitspraak met "een overeenkomstige uitwerking" als die van art. 1:20 komt een vermelding bij de akte "hier te lande", "op verzoek van een
belanghebbende dan wel ambtshalve", tenzij de openbare orde zich verzet. -/
@[artikel "1:20b" 1, artikel "1:20c"]
def art1_20b_vermelden (s : Buitenlandsstuk) (zelfdeUitwerking akteInNederland : Bool) (a : Inschrijfaanleiding) (nagekeken : Standverificatie) (gevraagd : List Bescheidstatus)
    (strijdMetOpenbareOrde : Bool) : Bool :=
  s.geldig && zelfdeUitwerking && akteInNederland && (a == .verzoekBelanghebbende || a == .ambtshalve) && art1_20c_magVermelden nagekeken gevraagd strijdMetOpenbareOrde

/-- **Geen buitenlandse scheiding in de akte als de gevraagde papieren ontbreken, de instantie niet bevoegd was, de openbare orde zich verzet of hier geen akte is.** Is alles in orde, dan wel, ook zonder
verzoek. -/
theorem art1_20b_lid1_voorwaarden :
    let v (s : Buitenlandsstuk) (akte : Bool) (a : Inschrijfaanleiding) (g : List Bescheidstatus) (strijd : Bool) := art1_20b_vermelden s true akte a ⟨true, false, false⟩ g strijd
    v {} true .ambtshalve [.overgelegd true] false = true ∧ v {} true .verzoekBelanghebbende [] false = true ∧ v {} true .ander [] false = false ∧
      v {} true .ambtshalve [.nietOvergelegd] false = false ∧ v {} true .ambtshalve [.overgelegd false] false = false ∧ v {} true .ambtshalve [] true = false ∧
      v {} false .ambtshalve [] false = false ∧ v { bevoegdeInstantie := false } true .ambtshalve [] false = false ∧
      art1_20b_vermelden {} true true .ambtshalve ⟨false, false, false⟩ [] false = false ∧ art1_20b_vermelden {} false true .ambtshalve ⟨true, false, false⟩ [] false = false := by decide

/-- Art. 1:20b lid 1, tweede zin: na een verandering van de geslachtsnaam in het buitenland komt er alleen "op verzoek van een belanghebbende" ook een vermelding bij de kinderen "voor zover hun naam
eveneens verandert". `magVermelden`: de akte of uitspraak zelf mag volgens de eerste zin worden vermeld (`art1_20b_vermelden`), want de tweede zin bouwt daarop voort ("tevens"). -/
@[artikel "1:20b" 1]
def art1_20b_lid1_kinderen (magVermelden geslachtsnaamVerandert : Bool) (a : Inschrijfaanleiding) (ks : List Naamkind) : List Nat :=
  if magVermelden && geslachtsnaamVerandert && a == .verzoekBelanghebbende then meeveranderend ks else []

/-- **Verandert een naam in het buitenland, dan moet iemand om de vermelding bij de kinderen vragen; na een Nederlands besluit gaat dat vanzelf** (art. 1:20a lid 1). Is de naam veranderd door een
onbevoegde instantie of in strijd met de openbare orde, dan komt er ook bij de kinderen niets. -/
theorem art1_20b_kinderenOpVerzoek (a : Inschrijfaanleiding) (ks : List Naamkind) (s : Buitenlandsstuk) (v : Standverificatie) (g : List Bescheidstatus) (o : Bool) :
    art1_20b_lid1_kinderen true true .verzoekBelanghebbende ks = art1_20a_lid1_kinderen true ks ∧ (a ≠ .verzoekBelanghebbende → art1_20b_lid1_kinderen true true a ks = []) ∧
      art1_20b_lid1_kinderen true false a ks = art1_20a_lid1_kinderen false ks ∧
      art1_20b_lid1_kinderen (art1_20b_vermelden { s with bevoegdeInstantie := false } true true a v g o) true a ks = [] ∧
      art1_20b_lid1_kinderen (art1_20b_vermelden s true true a v g true) true a ks = [] := by
  refine ⟨by simp [art1_20b_lid1_kinderen, art1_20a_lid1_kinderen], fun h => by simp [art1_20b_lid1_kinderen, h], by simp [art1_20b_lid1_kinderen, art1_20a_lid1_kinderen],
    by simp [art1_20b_lid1_kinderen, art1_20b_vermelden, Buitenlandsstuk.geldig], ?_⟩
  simp [art1_20b_lid1_kinderen, art1_20b_vermelden, art1_20c_magVermelden, art1_18_magOpmaken, art1_18c_weigeringen]

/-- Berichten aan en van de ambtenaar over latere vermeldingen. -/
@[artikel "1:20e" 1, artikel "1:20e" 2, artikel "1:20e" 3, artikel "1:20f" 1, artikel "1:20f" 2, artikel "1:20g"]
inductive Standbericht where
  /-- De griffier stuurt een uitspraak van art. 1:20 lid 1. -/
  | griffierAanAmbtenaar
  /-- De minister stuurt een naams- of naturalisatiebesluit. -/
  | ministerAanAmbtenaar
  /-- De notaris stuurt een akte van erkenning, of een uittreksel daarvan. -/
  | notarisAanAmbtenaar
  /-- Afschrift van de aangevulde geboorteakte aan de personen op wie die betrekking heeft (art. 1:20f lid 2). -/
  | aanBetrokkenen
  /-- Afschrift van de geboorteakte aan de ambtenaar die de akte van naamskeuze (art. 1:20f lid 1 en 2) of erkenning (lid 2) opmaakte. -/
  | aanOpmakendeAmbtenaar
  /-- Kennisgeving aan de bewaarder van het gezagsregister (art. 1:244). -/
  | aanGezagsregister
  deriving DecidableEq, Repr

/-- Wanneer een bericht de deur uit moet. -/
@[artikel "1:20e" 1, artikel "1:20e" 2, artikel "1:20e" 3]
inductive Berichttermijn where
  | nietEerderDan (dag : Dag)
  /-- Vanaf deze dag zonder uitstel. -/
  | onverwijldNa (dag : Dag)
  /-- De bepaling noemt geen tijd. -/
  | nietGenoemd
  deriving DecidableEq, Repr

/-- Art. 1:20e: de griffier stuurt een uitspraak "niet eerder dan drie maanden na de dag van de beschikking"; de minister en de notaris sturen hun stuk "onverwijld". Voor de berichten van
art. 1:20f en 1:20g noemt de wet geen tijd. `stuk`: de dag van de beschikking, het besluit of de akte. -/
@[artikel "1:20e" 1, artikel "1:20e" 2, artikel "1:20e" 3]
def Standbericht.termijn (stuk : Dag) : Standbericht → Berichttermijn
  | .griffierAanAmbtenaar => .nietEerderDan (art1_24_lid2_verzendenVanaf stuk)
  | .ministerAanAmbtenaar | .notarisAanAmbtenaar => .onverwijldNa stuk
  | _ => .nietGenoemd

/-- **De griffier moet wachten, de notaris mag dat juist niet.** De uitspraak komt pas bij de ambtenaar als die haar ook mag vermelden (art. 1:20 lid 1). -/
theorem art1_20e_wachten (d : Dag) :
    Standbericht.griffierAanAmbtenaar.termijn d = .nietEerderDan (Kalender.maandenLater d 3) ∧ Standbericht.notarisAanAmbtenaar.termijn d = .onverwijldNa d ∧
      Standbericht.ministerAanAmbtenaar.termijn d = .onverwijldNa d ∧ (∀ op, Kalender.maandenLater d 3 ≤ op → LatereVermelding.uitspraakNaamOfAfstamming.uitspraakRijp d op false = true) :=
  ⟨rfl, rfl, rfl, fun _ h => decide_eq_true h⟩

/-- Art. 1:20f lid 2 en 1:20g: welke berichten de ambtenaar stuurt nadat hij de vermelding aan een geboorteakte heeft toegevoegd. Na een naamskeuze of erkenning: aan de betrokkenen en aan de
"ambtenaar van de burgerlijke stand die de akte [...] heeft opgemaakt"; die is er niet bij een notariële akte (`doorNotaris`, art. 1:20e lid 3). Is de betrokkene minderjarig en blijkt "dat de
minderjarige is erkend, of dat een naam van hem is gewijzigd": aan het gezagsregister. `meerderjarigVerklaard`: volgens art. 1:253ha. -/
@[artikel "1:20f" 2, artikel "1:20g"]
def LatereVermelding.berichten (v : LatereVermelding) (geboren op : Datum) (naamGewijzigd : Bool) (doorNotaris meerderjarigVerklaard : Bool := false) : List Standbericht :=
  (if v == .naamskeuze || v == .erkenning then .aanBetrokkenen :: (if doorNotaris then [] else [.aanOpmakendeAmbtenaar]) else []) ++
    (if art1_233_minderjarig geboren op meerderjarigVerklaard && (v == .erkenning || naamGewijzigd) then [.aanGezagsregister] else [])

/-- **Wordt een kind van zeventien erkend, dan hoort ook het gezagsregister het; bij een kind van achttien niet, en bij een meerderjarig verklaarde moeder van zeventien ook niet.** Verandert de Koning de
naam van een kind, dan hoort alleen het register het. Na een erkenning bij de notaris is er geen opmakende ambtenaar die een afschrift krijgt. -/
theorem art1_20g_minderjarig :
    let kind : Datum := ⟨2008, 6, 1⟩
    LatereVermelding.erkenning.berichten kind ⟨2026, 5, 31⟩ false = [.aanBetrokkenen, .aanOpmakendeAmbtenaar, .aanGezagsregister] ∧
      LatereVermelding.erkenning.berichten kind ⟨2026, 6, 1⟩ false = [.aanBetrokkenen, .aanOpmakendeAmbtenaar] ∧
      LatereVermelding.naamskeuze.berichten kind ⟨2026, 5, 31⟩ true = [.aanBetrokkenen, .aanOpmakendeAmbtenaar, .aanGezagsregister] ∧
      LatereVermelding.naamswijzigingBijBesluit.berichten kind ⟨2026, 5, 31⟩ true = [.aanGezagsregister] ∧
      LatereVermelding.geslachtswijziging.berichten kind ⟨2026, 5, 31⟩ false = [] ∧
      LatereVermelding.erkenning.berichten kind ⟨2026, 5, 31⟩ false (meerderjarigVerklaard := true) = [.aanBetrokkenen, .aanOpmakendeAmbtenaar] ∧
      LatereVermelding.erkenning.berichten kind ⟨2026, 5, 31⟩ false (doorNotaris := true) = [.aanBetrokkenen, .aanGezagsregister] := by decide +kernel

/-- Een losse akte waarvan de gegevens in de geboorteakte komen. -/
@[artikel "1:20f" 1, artikel "1:20f" 2]
inductive Losseakte where
  | naamskeuze
  | erkenning
  deriving DecidableEq, Repr

/-- Art. 1:20f: tot welke dag de losse akte wordt bewaard: achttien maanden na de ontvangst van het afschrift. Lid 1 regelt dat alleen voor "een akte van naamskeuze" die bij het opmaken in de
geboorteakte wordt opgenomen; lid 2 voor een latere vermelding van een naamskeuze of een erkenning. Komt het afschrift niet, dan lopen de maanden alleen bij lid 2 vanaf het opmaken. `none`: het
artikel zegt het niet. -/
@[artikel "1:20f" 1, artikel "1:20f" 2]
def Losseakte.bewarenTot (l : Losseakte) (latereVermelding : Bool) (opgemaakt : Dag) (afschriftOntvangen : Option Dag) : Option Dag :=
  if !latereVermelding && l == .erkenning then none
  else match afschriftOntvangen with
    | some d => some (Kalender.maandenLater d 18)
    | none => if latereVermelding then some (Kalender.maandenLater opgemaakt 18) else none

/-- Art. 1:20f lid 1, eerste zin: neemt de ambtenaar "de gegevens van een akte van naamskeuze" op in de geboorteakte die hij opmaakt, dan stuurt hij een afschrift van die geboorteakte aan de ambtenaar die
de akte van naamskeuze opmaakte. Voor een erkenning van voor de geboorte zegt het lid dat niet. -/
@[artikel "1:20f" 1]
def Losseakte.berichtBijOpmaken : Losseakte → List Standbericht
  | .naamskeuze => [.aanOpmakendeAmbtenaar]
  | .erkenning => []

/-- **De ambtenaar kan een losse akte na achttien maanden alleen weggooien als hij het afschrift krijgt; daarom stuurt lid 1 het bij elke akte waarvoor het een bewaartermijn geeft.** -/
theorem art1_20f_lid1_afschrift (l : Losseakte) (o d : Dag) : (l.bewarenTot false o (some d)).isSome = l.berichtBijOpmaken.contains .aanOpmakendeAmbtenaar := by
  cases l <;> rfl

/-- **Voor de erkenning van een ongeboren kind, die meteen in de geboorteakte komt, noemt art. 1:20f geen bewaartermijn**; voor een naamskeuze van voor de geboorte wel. Komt het afschrift niet aan, dan
heeft alleen lid 2 een vangnet. -/
theorem art1_20f_ongeborenErkend (o d : Dag) :
    Losseakte.erkenning.bewarenTot false o (some d) = none ∧ Losseakte.naamskeuze.bewarenTot false o (some d) = some (Kalender.maandenLater d 18) ∧
      Losseakte.erkenning.bewarenTot true o (some d) = some (Kalender.maandenLater d 18) ∧ Losseakte.erkenning.bewarenTot true o none = some (Kalender.maandenLater o 18) ∧
      Losseakte.naamskeuze.bewarenTot false o none = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Akten van inschrijving in Den Haag (art. 1:21) -/

/-- Wat over een huwelijk of geregistreerd partnerschap is beslist of ingeschreven (art. 1:21 lid 1). -/
@[artikel "1:21" 1]
inductive Relatieuitspraak where
  | nietigverklaring
  | echtscheiding
  | ontbindingPartnerschap
  | ontbindingNaScheidingVanTafelEnBed
  /-- "de vernietiging van zulk een ingeschreven uitspraak"; `ingeschreven`: de vernietigde uitspraak is ingeschreven. -/
  | vernietigingUitspraak (ingeschreven : Bool)
  /-- "de beëindiging van een geregistreerd partnerschap, bedoeld in artikel 80c, onder c": met wederzijds goedvinden. -/
  | beeindigingGoedvinden
  /-- "of de vernietiging daarvan". -/
  | vernietigingBeeindiging
  /-- Iets anders, zoals een scheiding van tafel en bed. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:21 lid 1: maakt de ambtenaar in Den Haag een akte van inschrijving op? Alleen als de akte van het huwelijk of partnerschap "niet in de Nederlandse registers" staat, en van een uitspraak
alleen "in kracht van gewijsde". Gekozen lezing: een beëindiging met wederzijds goedvinden wordt ook ingeschreven, zonder gewijsde, want daar is geen uitspraak (art. 1:80c lid 1 onder c). Andere
lezing: het lid gaat alleen over uitspraken, en die woorden missen dan doel. -/
@[artikel "1:21" 1]
def art1_21_inschrijven (u : Relatieuitspraak) (krachtVanGewijsde akteInNederland : Bool) : Bool :=
  !akteInNederland && match u with
    | .vernietigingUitspraak ingeschreven => krachtVanGewijsde && ingeschreven
    | .beeindigingGoedvinden => true
    | .andere => false
    | _ => krachtVanGewijsde

/-- **Een onherroepelijke echtscheiding komt altijd ergens terecht, en nooit op twee manieren**: staat de huwelijksakte in Nederland, dan als latere vermelding (art. 1:20 lid 2), en anders als akte
van inschrijving in Den Haag. -/
theorem art1_21_ofLatereVermelding (d op : Dag) (f : Moederakte → Bool) :
    art1_21_inschrijven .echtscheiding true (f .huwelijksOfPartnerschapsakte) = (LatereVermelding.echtscheidingOfOntbinding.toevoegenAan d op true f).isEmpty := by
  cases h : f .huwelijksOfPartnerschapsakte <;> cases g : f .geboorteakte <;>
    simp [art1_21_inschrijven, LatereVermelding.toevoegenAan, LatereVermelding.uitspraakRijp, LatereVermelding.eistRelatieakte, LatereVermelding.akten, h, g]

/-- **Wordt een ingeschreven echtscheiding vernietigd, dan wordt ook dat ingeschreven; was zij niet ingeschreven, dan niet.** Zonder gewijsde komt er alleen een akte van een beëindiging met
wederzijds goedvinden. -/
theorem art1_21_vernietiging (u : Relatieuitspraak) :
    art1_21_inschrijven (.vernietigingUitspraak true) true false = true ∧ art1_21_inschrijven (.vernietigingUitspraak false) true false = false ∧
      (art1_21_inschrijven u false false = true ↔ u = .beeindigingGoedvinden) ∧ art1_21_inschrijven u true true = false ∧
      art1_21_inschrijven .andere true false = false ∧ art1_21_inschrijven .vernietigingBeeindiging true false = true := by
  refine ⟨rfl, rfl, ?_, by simp [art1_21_inschrijven], rfl, rfl⟩
  cases u <;> simp [art1_21_inschrijven]

/-- Art. 1:21 lid 2: het register waarin zij komen: "het daartoe bestemde register" in Den Haag (art. 1:17 lid 2). -/
@[artikel "1:21" 2]
def art1_21_lid2_register : Standregister := .rechterlijkeUitspraken

/-- **Dat register heeft alleen Den Haag.** -/
theorem art1_21_lid2_alleenDenHaag (g : String) : art1_21_lid2_register.bestaatIn g = true ↔ g = "'s-Gravenhage" := by
  simp [art1_21_lid2_register, Standregister.bestaatIn]

/-! ## Buitenlandse akten (art. 1:25–1:25b) -/

/-- Een persoon om wie de akte gaat. -/
@[artikel "1:25" 1, artikel "1:25" 2, artikel "1:25c" 1]
structure Aktebetrokkene where
  /-- Nu Nederlander, of ooit Nederlander of Nederlands onderdaan niet-Nederlander geweest. -/
  isOfWasNederlander : Bool
  verblijf : Verblijf
  /-- Er moet op grond van Boek 1 een latere vermelding bij de geboorteakte. -/
  latereVermeldingNodig : Bool := false
  deriving Repr

/-- Art. 1:25 lid 1 onder b: rechtmatig verblijf "op grond van artikel 8, onder c en d" van de Vreemdelingenwet 2000: met een verblijfsvergunning asiel (c), of met een EU-verblijfsvergunning voor
langdurig ingezetenen met de aantekening over internationale bescherming (d). "En" leest het model als "of": anders zou iemand twee vergunningen tegelijk moeten hebben. -/
@[artikel "1:25" 1, artikel "1:25c" 1]
def Aktebetrokkene.asielstatus (b : Aktebetrokkene) (dag : Dag) : Bool :=
  (art8_gronden b.verblijf dag).any fun r => r == .c || r == .d

/-- Wat in Den Haag kan worden ingeschreven. -/
@[artikel "1:25" 1, artikel "1:25b", artikel "1:25g" 1]
inductive Buitenlandseakte where
  | geboorte
  | huwelijk
  | partnerschap
  | overlijden
  /-- Art. 1:25g lid 1: een buitenlandse akte of uitspraak die de geboortegegevens vaststelt. -/
  | geboortevaststelling
  deriving DecidableEq, Repr

@[artikel "1:25" 2, artikel "1:25g" 1]
def Buitenlandseakte.overGeboorte (soort : Buitenlandseakte) : Bool := soort == .geboorte || soort == .geboortevaststelling

/-- Art. 1:25 lid 1 en 2: gaat de akte over iemand van wie zij kan worden ingeschreven? Lid 1: elke akte van een (oud-)Nederlander of iemand met een asielstatus. Lid 2: van een andere vreemdeling alleen
de geboorteakte, en alleen als er "een latere vermelding aan de akte van geboorte moet worden toegevoegd". -/
@[artikel "1:25" 1, artikel "1:25" 2]
def Aktebetrokkene.groepArt25 (b : Aktebetrokkene) (soort : Buitenlandseakte) (dag : Dag) : Bool :=
  b.isOfWasNederlander || b.asielstatus dag || (soort.overGeboorte && b.latereVermeldingNodig)

/-- Of de Haagse ambtenaar inschrijft. -/
@[artikel "1:25" 1, artikel "1:25" 3]
inductive Inschrijfuitkomst where
  /-- "worden [...] ingeschreven" -/
  | moet
  /-- "kan ook ambtshalve" -/
  | kan
  | niet
  deriving DecidableEq, Repr

/-- Art. 1:25 lid 1, 2, 3 en 5: inschrijven in Den Haag van een buitenlandse akte die volgens de plaatselijke voorschriften door een bevoegde instantie is opgemaakt. Op bevel van het openbaar ministerie
of op verzoek van een belanghebbende moet het; ambtshalve kan het. Na een last van de rechtbank moet het ook: bij een adoptie gaat die over de geboorteakte (lid 5), volgens art. 1:26b kan zij over elke akte
van dit artikel gaan. -/
@[artikel "1:25" 1, artikel "1:25" 2, artikel "1:25" 3, artikel "1:25" 5]
def art1_25_inschrijven (s : Buitenlandsstuk) (soort : Buitenlandseakte) (b : Aktebetrokkene) (a : Inschrijfaanleiding) (dag : Dag) : Inschrijfuitkomst :=
  if s.geldig && b.groepArt25 soort dag then
    match a with
    | .bevelOpenbaarMinisterie | .verzoekBelanghebbende | .lastRechtbank => .moet
    | .ambtshalve => .kan
    | .ander => .niet
  else .niet

/-- **Een akte van een onbevoegde instantie wordt nooit ingeschreven, ook niet van een Nederlander.** Een goede akte wel: op verzoek moet het, uit zichzelf kan het. -/
theorem art1_25_bevoegdeInstantie (s : Buitenlandsstuk) (soort : Buitenlandseakte) (b : Aktebetrokkene) (a : Inschrijfaanleiding) (dag : Dag) (n : b.isOfWasNederlander = true) :
    art1_25_inschrijven { s with bevoegdeInstantie := false } soort b a dag = .niet ∧ art1_25_inschrijven { s with volgensPlaatselijkeVoorschriften := false } soort b a dag = .niet ∧
      art1_25_inschrijven {} soort b .verzoekBelanghebbende dag = .moet ∧ art1_25_inschrijven {} soort b .bevelOpenbaarMinisterie dag = .moet ∧
      art1_25_inschrijven {} soort b .ambtshalve dag = .kan ∧ art1_25_inschrijven {} soort b .ander dag = .niet := by
  simp [art1_25_inschrijven, Buitenlandsstuk.geldig, Aktebetrokkene.groepArt25, n]

/-- **Van een vreemdeling zonder asielstatus kan alleen de geboorteakte worden ingeschreven, en alleen als er iets bij moet worden vermeld** (lid 2), dus niet zijn huwelijksakte. -/
theorem art1_25_lid2_vreemdeling (b : Aktebetrokkene) (dag : Dag) (soort : Buitenlandseakte) (n : b.isOfWasNederlander = false) (s : b.asielstatus dag = false) :
    (b.groepArt25 soort dag = true ↔ soort.overGeboorte = true ∧ b.latereVermeldingNodig = true) ∧ b.groepArt25 .huwelijk dag = false := by
  simp [Aktebetrokkene.groepArt25, n, s, Buitenlandseakte.overGeboorte]

/-- Art. 1:25g lid 1: voor een buitenlandse akte of uitspraak met "een overeenkomstige uitwerking" als een beschikking van art. 1:25c gelden "de artikelen 25 tot en met 25b": dezelfde groep, dezelfde
aanleidingen, dezelfde verbeteringen en latere vermeldingen. Zij wordt niet ingeschreven als de openbare orde zich verzet. -/
@[artikel "1:25g" 1]
def art1_25g_inschrijven (s : Buitenlandsstuk) (zelfdeUitwerking : Bool) (b : Aktebetrokkene) (a : Inschrijfaanleiding) (dag : Dag) (strijdMetOpenbareOrde : Bool) : Inschrijfuitkomst :=
  if zelfdeUitwerking && !strijdMetOpenbareOrde then art1_25_inschrijven s .geboortevaststelling b a dag else .niet

/-- **Een buitenlandse vaststelling van de geboorte wordt ingeschreven zoals een geboorteakte, tenzij de openbare orde zich verzet of zij iets anders doet dan art. 1:25c.** Een onbevoegde rechter telt ook
hier niet. -/
theorem art1_25g_zoalsGeboorteakte (s : Buitenlandsstuk) (b : Aktebetrokkene) (a : Inschrijfaanleiding) (dag : Dag) (z : Bool) :
    art1_25g_inschrijven s true b a dag false = art1_25_inschrijven s .geboorte b a dag ∧ art1_25g_inschrijven s z b a dag true = .niet ∧
      art1_25g_inschrijven s false b a dag false = .niet ∧ art1_25g_inschrijven { s with bevoegdeInstantie := false } z b a dag false = .niet := by
  refine ⟨by cases a <;> simp [art1_25g_inschrijven, art1_25_inschrijven, Aktebetrokkene.groepArt25, Buitenlandseakte.overGeboorte], by simp [art1_25g_inschrijven],
    by simp [art1_25g_inschrijven], by cases z <;> simp [art1_25g_inschrijven, art1_25_inschrijven, Buitenlandsstuk.geldig]⟩

/-- Art. 1:25 lid 4, 1:44 lid 1 onder i en 1:58 lid 1: heeft deze partner Nederlanderschap of een sterk verblijfsrecht (art. 8 onder b, d of e Vw 2000)? -/
@[artikel "1:25" 4, artikel "1:44" 1, artikel "1:58" 1]
def sterkVerblijfsrecht (nederlander : Bool) (v : Verblijf) (dag : Dag) : Bool :=
  nederlander || (art8_gronden v dag).any fun r => r == .b || r == .d || r == .e

/-- **Een Unieburger heeft een sterk verblijfsrecht, maar geen asielstatus**: hij hoeft bij de inschrijving van zijn huwelijk niets te verklaren, en zijn huwelijksakte zelf valt niet onder art. 1:25 lid 1
onder b. Voor wie een asielvergunning heeft, is het omgekeerd. -/
theorem art1_25_unieburger :
    let unie : Verblijf := { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true }
    let asiel : Verblijf := { status := .andere, vergunningen := [{ soort := .asiel, vanaf := 0, tot := none }] }
    let b (v : Verblijf) : Aktebetrokkene := { isOfWasNederlander := false, verblijf := v }
    sterkVerblijfsrecht false unie 100 = true ∧ (b unie).asielstatus 100 = false ∧ (b unie).groepArt25 .huwelijk 100 = false ∧
      sterkVerblijfsrecht false asiel 100 = false ∧ (b asiel).asielstatus 100 = true ∧ (b asiel).groepArt25 .huwelijk 100 = true := by decide +kernel

/-- Een echtgenoot of geregistreerde partner op de in te schrijven akte. -/
@[artikel "1:25" 4]
structure Aktepartner where
  nederlander : Bool
  verblijf : Verblijf
  deriving Repr

/-- Wat de partners verklaren (art. 1:25 lid 4). -/
@[artikel "1:25" 4]
inductive Partnerverklaring where
  /-- "inzake het verblijfsrecht" van wie niet de Nederlandse nationaliteit bezit. -/
  | verblijfsrecht
  /-- Dat het huwelijk of partnerschap "niet is aangegaan met het oogmerk om verblijfsrecht in Nederland te verkrijgen". -/
  | geenSchijnhuwelijk
  deriving DecidableEq, Repr

/-- Art. 1:25 lid 4: wat de partners verklaren voordat hun huwelijks- of partnerschapsakte wordt ingeschreven. Alleen op verzoek van een belanghebbende, als een van beiden geen Nederlander is en geen
sterk verblijfsrecht heeft; niet als er "ten minste tien jaren zijn verstreken" of als het huwelijk of partnerschap is geëindigd. De partners "dienen" de verklaring af te leggen; wat er gebeurt als zij dat
niet doen, zegt de wet niet. `art1_25_inschrijven` rekent er daarom niet mee. -/
@[artikel "1:25" 4]
def art1_25_lid4_verklaring (soort : Buitenlandseakte) (a : Inschrijfaanleiding) (partner1 partner2 : Aktepartner) (geeindigd : Bool) (gesloten op : Dag) : List Partnerverklaring :=
  let sterk (p : Aktepartner) := sterkVerblijfsrecht p.nederlander p.verblijf op
  if (soort == .huwelijk || soort == .partnerschap) && a == .verzoekBelanghebbende && !(sterk partner1 && sterk partner2) && !geeindigd && !decide (Kalender.jarenLater gesloten 10 ≤ op) then
    [.verblijfsrecht, .geenSchijnhuwelijk]
  else []

/-- **Wie een asielvergunning heeft en zijn huwelijk wil laten inschrijven, verklaart dat het geen schijnhuwelijk is; twee Nederlanders hoeven dat niet.** Ook niet als het openbaar ministerie de
inschrijving beveelt, na tien jaar, na het einde van het huwelijk of voor een geboorteakte. -/
theorem art1_25_lid4_wanneer :
    let nl : Aktepartner := ⟨true, { status := .andere }⟩
    let asiel : Aktepartner := ⟨false, { status := .andere, vergunningen := [{ soort := .asiel, vanaf := 0, tot := none }] }⟩
    let beide : List Partnerverklaring := [.verblijfsrecht, .geenSchijnhuwelijk]
    let gesloten := Datum.nr ⟨2016, 3, 1⟩
    let dag := Datum.nr ⟨2026, 2, 28⟩
    art1_25_lid4_verklaring .huwelijk .verzoekBelanghebbende nl asiel false gesloten dag = beide ∧ art1_25_lid4_verklaring .partnerschap .verzoekBelanghebbende asiel nl false gesloten dag = beide ∧
      art1_25_lid4_verklaring .huwelijk .verzoekBelanghebbende nl nl false gesloten dag = [] ∧ art1_25_lid4_verklaring .huwelijk .bevelOpenbaarMinisterie nl asiel false gesloten dag = [] ∧
      art1_25_lid4_verklaring .huwelijk .verzoekBelanghebbende nl asiel false gesloten (dag + 1) = [] ∧ art1_25_lid4_verklaring .huwelijk .verzoekBelanghebbende nl asiel true gesloten dag = [] ∧
      art1_25_lid4_verklaring .geboorte .verzoekBelanghebbende nl asiel false gesloten dag = [] := by decide +kernel

/-- Waaruit een fout in de in te schrijven akte blijkt (art. 1:25 lid 7). -/
@[artikel "1:25" 7]
inductive Verbeterbron where
  /-- Een akte in de Nederlandse registers, ook een hier ingeschreven buitenlandse akte. -/
  | akteInNederlandsRegister
  /-- Een rechterlijke uitspraak, ook van een buitenlandse rechter. -/
  | rechterlijkeUitspraak
  | anders
  deriving DecidableEq, Repr

/-- Een fout in een in te schrijven akte. -/
@[artikel "1:25" 7]
structure Aktefout where
  staatEr : String
  juist : String
  /-- Een kennelijke misslag, schrijf- of spelfout. -/
  kennelijk : Bool
  bron : Verbeterbron
  deriving DecidableEq, Repr

/-- Art. 1:25 lid 7, eerste zin: kan de ambtenaar deze fout ambtshalve verbeteren? Hij moet haar vaststellen "op grond van een hier te lande in de registers [...] opgenomen akte of op grond van een
rechterlijke uitspraak". -/
@[artikel "1:25" 7]
def Aktefout.verbeterbaar (f : Aktefout) : Bool := f.kennelijk && f.bron != .anders

/-- Lid 7: wat er in de akte van inschrijving komt te staan, als de ambtenaar verbetert wat hij kan verbeteren. -/
@[artikel "1:25" 7]
def Aktefout.inAkte (f : Aktefout) : String := if f.verbeterbaar then f.juist else f.staatEr

/-- Lid 7, tweede zin: "De verbeteringen worden afzonderlijk in de akte vermeld." -/
@[artikel "1:25" 7]
def art1_25_lid7_vermeld (fouten : List Aktefout) : List (String × String) := (fouten.filter (·.verbeterbaar)).map fun f => (f.staatEr, f.juist)

/-- **Wat de ambtenaar anders overneemt dan het er stond, staat als verbetering in de akte.** Blijkt de fout alleen uit een paspoort, dan neemt hij haar over. -/
theorem art1_25_lid7_zichtbaar (fs : List Aktefout) (f : Aktefout) (h : f ∈ fs) :
    (f.inAkte ≠ f.staatEr → (f.staatEr, f.juist) ∈ art1_25_lid7_vermeld fs) ∧ { f with bron := .anders }.inAkte = f.staatEr ∧ { f with kennelijk := false }.inAkte = f.staatEr ∧
      { f with kennelijk := true, bron := .akteInNederlandsRegister }.inAkte = f.juist ∧ { f with kennelijk := true, bron := .rechterlijkeUitspraak }.inAkte = f.juist := by
  refine ⟨fun hv => ?_, by simp [Aktefout.inAkte, Aktefout.verbeterbaar], by simp [Aktefout.inAkte, Aktefout.verbeterbaar], rfl, rfl⟩
  refine List.mem_map.2 ⟨f, List.mem_filter.2 ⟨h, ?_⟩, rfl⟩
  cases hb : f.verbeterbaar
  · simp [Aktefout.inAkte, hb] at hv
  · rfl

/-- Wat er in het buitenland is verbeterd (art. 1:25a). -/
@[artikel "1:25a" 1, artikel "1:25a" 2]
inductive Buitenlandsefout where
  | kennelijkeMisslag
  | kennelijkeSchrijfOfSpelfout
  /-- Een andere verandering. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:25a: een verbetering in de buitenlandse akte, door een bevoegde instantie (`verbetering`), komt met een latere vermelding in de akte van inschrijving. Lid 1: een misslag die "na de
inschrijving" is verbeterd, "wordt" overgenomen als "een afschrift van de beslissing tot verbetering en een afschrift van de verbeterde akte zijn overgelegd". Lid 2: een schrijf- of spelfout "kunnen"
ambtshalve worden verbeterd "aan de hand van een afschrift van de verbeterde akte". Geldt ook voor een inschrijving volgens art. 1:25g. `ingeschreven`: er is al een akte van inschrijving; anders wordt de
verbeterde akte zelf ingeschreven. -/
@[artikel "1:25a" 1, artikel "1:25a" 2, artikel "1:25g" 1]
def art1_25a_overnemen (ingeschreven : Bool) (verbetering : Buitenlandsstuk) (fout : Buitenlandsefout) (afschriftBeslissing afschriftVerbeterdeAkte : Bool) : Inschrijfuitkomst :=
  if ingeschreven && verbetering.geldig && afschriftVerbeterdeAkte then
    match fout with
    | .kennelijkeMisslag => if afschriftBeslissing then .moet else .niet
    | .kennelijkeSchrijfOfSpelfout => .kan
    | .andere => .niet
  else .niet

/-- **Zonder de verbeterde akte verandert er niets, ook geen spelfout.** Voor een misslag is ook de beslissing nodig, en dan moet de ambtenaar haar overnemen; een spelfout kan hij uit zichzelf
overnemen. -/
theorem art1_25a_verbeterdeAkte (v : Buitenlandsstuk) (f : Buitenlandsefout) (b i : Bool) :
    art1_25a_overnemen i v f b false = .niet ∧ art1_25a_overnemen true {} .kennelijkeSchrijfOfSpelfout b true = .kan ∧
      (art1_25a_overnemen true {} .kennelijkeMisslag b true = .moet ↔ b = true) ∧ art1_25a_overnemen true {} .kennelijkeMisslag false true = .niet ∧
      art1_25a_overnemen i { v with bevoegdeInstantie := false } f b true = .niet ∧ art1_25a_overnemen false v f b true = .niet := by
  refine ⟨by simp [art1_25a_overnemen], rfl, by cases b <;> decide, rfl, by simp [art1_25a_overnemen, Buitenlandsstuk.geldig], by simp [art1_25a_overnemen]⟩

/-- Art. 1:25b: aan welke ingeschreven akten latere vermeldingen komen, letterlijk. **De akte van registratie van een partnerschap ontbreekt**, hoewel art. 1:25
die ook laat inschrijven en art. 1:20a er vermeldingen aan koppelt. -/
@[artikel "1:25b", artikel "1:25g" 1]
def Buitenlandseakte.latereVermeldingLetterlijk : Buitenlandseakte → Bool
  | .partnerschap => false
  | _ => true

/-- **Alleen aan een ingeschreven buitenlands partnerschap komt naar de letter geen latere vermelding**, terwijl art. 1:20a lid 2 de beëindiging ervan juist aan die akte toevoegt. -/
theorem art1_25b_partnerschapOntbreekt (soort : Buitenlandseakte) :
    (soort.latereVermeldingLetterlijk = false ↔ soort = .partnerschap) ∧ LatereVermelding.beeindigingPartnerschap.akten = [.huwelijksOfPartnerschapsakte] := by
  cases soort <;> decide

/-! ## Een geboorteakte vaststellen (art. 1:25c–1:25f) -/

/-- Wie de rechtbank Den Haag om een vaststelling of een wijziging daarvan kan vragen. -/
@[artikel "1:25c" 1, artikel "1:25d"]
inductive VerzoekerArt25c where
  | openbaarMinisterie
  | belanghebbende
  | haagseAmbtenaar
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:25c lid 1 onder a, b en c: voor wie de rechtbank Den Haag de geboortegegevens kan vaststellen. -/
@[artikel "1:25c" 1]
def Aktebetrokkene.groepArt25c (b : Aktebetrokkene) (dag : Dag) : Bool := b.isOfWasNederlander || b.asielstatus dag || b.latereVermeldingNodig

/-- **Voor wie een buitenlandse geboorteakte kan worden ingeschreven, kan de rechtbank er ook een vaststellen**: de drie groepen van art. 1:25c zijn die van art. 1:25 lid 1 en 2. Voor een andere akte is de
groep van art. 1:25 kleiner. -/
theorem art1_25c_zelfdeGroep (b : Aktebetrokkene) (dag : Dag) (v : Verblijf) (h : art8_gronden v dag = []) :
    b.groepArt25c dag = b.groepArt25 .geboorte dag ∧ ({ isOfWasNederlander := false, verblijf := v, latereVermeldingNodig := true } : Aktebetrokkene).groepArt25c dag = true ∧
      ({ isOfWasNederlander := false, verblijf := v, latereVermeldingNodig := true } : Aktebetrokkene).groepArt25 .huwelijk dag = false := by
  simp [Aktebetrokkene.groepArt25c, Aktebetrokkene.groepArt25, Buitenlandseakte.overGeboorte, Aktebetrokkene.asielstatus, h]

/-- Art. 1:25c lid 1: kan de rechtbank Den Haag op verzoek de gegevens voor een geboorteakte vaststellen? "ten aanzien van een buiten Nederland geboren persoon" van wie geen geldige akte "is opgemaakt of
kan worden overgelegd" (`akteBeschikbaar`). -/
@[artikel "1:25c" 1]
def art1_25c_vaststellen (v : VerzoekerArt25c) (buitenNederlandGeboren akteBeschikbaar : Bool) (b : Aktebetrokkene) (dag : Dag) : Bool :=
  v != .ander && buitenNederlandGeboren && !akteBeschikbaar && b.groepArt25c dag

/-- **Wie in Rotterdam is geboren, krijgt geen vaststelling uit Den Haag, ook al ontbreekt zijn akte**; daarvoor is er de aanvulling van het register op verzoek (art. 1:24 lid 1). Wie buiten Nederland is
geboren wel, maar niet op verzoek van een buitenstaander en niet als er een goede akte is. -/
theorem art1_25c_buitenNederland (v : VerzoekerArt25c) (b : Aktebetrokkene) (a : Bool) (dag : Dag) (n : b.isOfWasNederlander = true) :
    art1_25c_vaststellen v false a b dag = false ∧ (Registerfout.ontbreekt .akte).kanHersteld (some .belanghebbende) = true ∧
      (art1_25c_vaststellen v true false b dag = true ↔ v ≠ .ander) ∧ art1_25c_vaststellen v true true b dag = false := by
  refine ⟨by simp [art1_25c_vaststellen], rfl, by simp [art1_25c_vaststellen, Aktebetrokkene.groepArt25c, n], by simp [art1_25c_vaststellen]⟩

/-- Een gegeven van een ouder in de vaststelling (art. 1:25c lid 2). -/
@[artikel "1:25c" 2]
inductive Oudergegeven where
  | geslachtsnaam
  | voornamen
  | geboorteplaats
  | geboortedag
  deriving DecidableEq, Repr

/-- Moeder of vader. -/
@[artikel "1:25c" 2, artikel "1:198" 1, artikel "1:199"]
inductive Ouderrol where
  | moeder
  | vader
  deriving DecidableEq, Repr

/-- Art. 1:25c lid 2, eerste zin: "De rechtbank houdt rekening met alle bewijzen en aanwijzingen" over de omstandigheden en het tijdstip van de geboorte. `voorhanden`: wat er is; `meegewogen`: wat zij
heeft meegewogen. -/
@[artikel "1:25c" 2]
def art1_25c_lid2_allesGewogen (voorhanden meegewogen : List String) : Bool := voorhanden.all meegewogen.contains

/-- Art. 1:25c lid 2, tweede zin: welke gegevens van de vader en de moeder worden vastgesteld: naam, voornamen, plaats en dag van geboorte, elk "voor zover daarvoor aanwijzingen zijn verkregen". -/
@[artikel "1:25c" 2]
def art1_25c_lid2_ouders (aanwijzingVoor : Ouderrol → Oudergegeven → Bool) : List (Ouderrol × Oudergegeven) :=
  [Ouderrol.vader, .moeder].flatMap fun r => ([.geslachtsnaam, .voornamen, .geboorteplaats, .geboortedag].filter (aanwijzingVoor r)).map (r, ·)

/-- **Waarvoor een aanwijzing is, wordt vastgesteld, en de rest niet**: is over de vader niets bekend, dan komt hij er niet in. Laat de rechtbank één aanwijzing liggen, dan heeft zij niet alles
meegewogen. -/
theorem art1_25c_lid2_aanwijzingen (f : Ouderrol → Oudergegeven → Bool) (r : Ouderrol) (g : Oudergegeven) (x : String) (xs m : List String) (h : x ∉ m) :
    ((r, g) ∈ art1_25c_lid2_ouders f ↔ f r g = true) ∧ art1_25c_lid2_allesGewogen (x :: xs) m = false ∧ art1_25c_lid2_allesGewogen xs xs = true := by
  refine ⟨?_, by simp [art1_25c_lid2_allesGewogen, h], by simp [art1_25c_lid2_allesGewogen]⟩
  cases r <;> cases g <;> simp [art1_25c_lid2_ouders]

/-- Art. 1:25d: de rechtbank Den Haag kan de vaststelling op verzoek van dezelfde personen wijzigen, "op grond dat de vastgestelde gegevens onjuist of onvolledig zijn". -/
@[artikel "1:25d"]
def art1_25d_wijzigen (v : VerzoekerArt25c) (onjuist onvolledig : Bool) : Bool := v != .ander && (onjuist || onvolledig)

/-- **Een goede vaststelling verandert niet meer omdat iemand het vraagt**; ontbreekt er iets of klopt iets niet, dan kan het wel. -/
theorem art1_25d_nietZomaar (v : VerzoekerArt25c) (o : Bool) :
    art1_25d_wijzigen v false false = false ∧ (art1_25d_wijzigen v true o = true ↔ v ≠ .ander) ∧ (art1_25d_wijzigen v o true = true ↔ v ≠ .ander) := by
  simp [art1_25d_wijzigen]

/-- Wat er over een geboorte buiten Nederland is. -/
@[artikel "1:4" 4, artikel "1:25" 5, artikel "1:25c" 3, artikel "1:25g" 2]
inductive Buitenlandsgeboortestuk where
  | geboorteakte (s : Buitenlandsstuk)
  /-- Een akte of uitspraak van art. 1:25g lid 1; `strijdMetOpenbareOrde` staat inschrijving in de weg. -/
  | gelijkwaardig (s : Buitenlandsstuk) (strijdMetOpenbareOrde : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Is er een geboorteakte die aan art. 1:25 lid 1 voldoet? -/
@[artikel "1:25c" 1]
def Buitenlandsgeboortestuk.geldigeAkte : Buitenlandsgeboortestuk → Bool
  | .geboorteakte s => s.geldig
  | _ => false

/-- Wat de rechtbank voor de geboorteakte ambtshalve toevoegt aan een adoptie of een wijziging van de voornamen. -/
@[artikel "1:4" 4, artikel "1:25" 5, artikel "1:25c" 3, artikel "1:25g" 2]
inductive Geboortelast where
  | lastTotInschrijving
  /-- De beschikking van art. 1:25c, waarin de geboortegegevens worden vastgesteld. -/
  | vaststelling
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 4, 1:25 lid 5, 1:25c lid 3 en 1:25g lid 2: is voor een buiten Nederland geboren persoon een geboorteakte nodig, dan gelast de rechtbank de inschrijving van wat er is, en anders stelt zij
de gegevens vast. Niets is nodig als er al een akte in de Nederlandse registers staat. -/
@[artikel "1:4" 4, artikel "1:25" 5, artikel "1:25c" 3, artikel "1:25g" 2]
def Buitenlandsgeboortestuk.last (stuk : Buitenlandsgeboortestuk) (buitenNederlandGeboren alIngeschreven : Bool) (b : Aktebetrokkene) (dag : Dag) : Option Geboortelast :=
  let uitkomst := match stuk with
    | .geboorteakte s => art1_25_inschrijven s .geboorte b .lastRechtbank dag
    | .gelijkwaardig s strijd => art1_25g_inschrijven s true b .lastRechtbank dag strijd
    | .geen => .niet
  if !buitenNederlandGeboren || alIngeschreven then none
  else if uitkomst != .niet then some .lastTotInschrijving
  else if !stuk.geldigeAkte && b.groepArt25c dag then some .vaststelling else none

/-- Art. 1:25 lid 5, 1:25c lid 3 en 1:25g lid 2: spreekt de rechtbank een adoptie uit, dan zorgt zij "ambtshalve afzonderlijk" voor de geboorteakte. De adoptie komt als latere vermelding in die akte
(art. 1:20 lid 1 onder a en 1:20a lid 1), dus ook een vreemdeling valt onder art. 1:25 lid 2 en 1:25c lid 1 onder c. -/
@[artikel "1:25" 5, artikel "1:25c" 3, artikel "1:25g" 2]
def art1_25_bijAdoptie (uitgesproken buitenNederlandGeboren alIngeschreven : Bool) (stuk : Buitenlandsgeboortestuk) (b : Aktebetrokkene) (dag : Dag) : Option Geboortelast :=
  let vermelding := LatereVermelding.uitspraakNaamOfAfstamming.akten.contains .geboorteakte
  if uitgesproken then stuk.last buitenNederlandGeboren alIngeschreven { b with latereVermeldingNodig := vermelding } dag else none

/-- **Elk kind dat uit het buitenland wordt geadopteerd, krijgt een akte in Den Haag, ook als het geen Nederlander is en zonder dat iemand erom vraagt.** Is er een goede akte of een gelijkwaardige
uitspraak, dan wordt die ingeschreven; anders stelt de rechtbank de gegevens vast, ook als de akte van een onbevoegde komt. -/
theorem art1_25_adoptie (b : Aktebetrokkene) (dag : Dag) (stuk : Buitenlandsgeboortestuk) (x y : Bool) :
    art1_25_bijAdoptie true true false (.geboorteakte {}) b dag = some .lastTotInschrijving ∧ art1_25_bijAdoptie true true false (.gelijkwaardig {} false) b dag = some .lastTotInschrijving ∧
      art1_25_bijAdoptie true true false .geen b dag = some .vaststelling ∧ art1_25_bijAdoptie true true false (.geboorteakte { bevoegdeInstantie := false }) b dag = some .vaststelling ∧
      art1_25_bijAdoptie true true false (.gelijkwaardig {} true) b dag = some .vaststelling ∧
      art1_25_bijAdoptie true false x stuk b dag = none ∧ art1_25_bijAdoptie true x true stuk b dag = none ∧ art1_25_bijAdoptie false x y stuk b dag = none := by
  have h : LatereVermelding.uitspraakNaamOfAfstamming.akten.contains .geboorteakte = true := by decide
  simp only [art1_25_bijAdoptie, h]
  simp [Buitenlandsgeboortestuk.last, Buitenlandsgeboortestuk.geldigeAkte, art1_25_inschrijven, art1_25g_inschrijven, Aktebetrokkene.groepArt25, Aktebetrokkene.groepArt25c,
    Buitenlandsstuk.geldig, Buitenlandseakte.overGeboorte]

/-- **Voor een vreemdeling die buiten de drie groepen van art. 1:25c valt, stelt de rechtbank niets vast**, ook niet als er geen akte is. -/
theorem art1_25c_lid3_buitenDeGroep (b : Aktebetrokkene) (dag : Dag) (x y : Bool) (h : b.groepArt25c dag = false) :
    Buitenlandsgeboortestuk.geen.last x y b dag = none := by
  simp [Buitenlandsgeboortestuk.last, h]

/-- Een beschikking over de geboortegegevens. -/
@[artikel "1:25f" 2, artikel "1:25f" 3]
inductive Geboortebeschikking where
  /-- Art. 1:25c. -/
  | vaststelling
  /-- Art. 1:25d. -/
  | wijziging
  deriving DecidableEq, Repr

/-- Art. 1:25f lid 2 en 3: van een vaststelling maakt de Haagse ambtenaar een akte van inschrijving op; van een wijziging komt een latere vermelding bij die akte. -/
@[artikel "1:25f" 2, artikel "1:25f" 3]
def Geboortebeschikking.verwerking : Geboortebeschikking → Herstelwijze
  | .vaststelling => .nieuweAkte
  | .wijziging => .latereVermelding

/-- **Wordt een vaststelling later gewijzigd, dan blijft er één akte**: de wijziging wordt erbij vermeld, zoals de verbetering van een gewone akte (art. 1:24b lid 2). -/
theorem art1_25f_eenAkte (b : Geboortebeschikking) : (b.verwerking = .nieuweAkte ↔ b = .vaststelling) ∧ Geboortebeschikking.wijziging.verwerking = Registerfout.onvolledigOfMisslag.herstel := by
  cases b <;> decide

/-- De akte die de Haagse ambtenaar van een vaststelling opmaakt. -/
@[artikel "1:25f" 2]
structure Vaststellingsakte where
  gegevens : List String
  /-- De akte vermeldt uitdrukkelijk dat zij in overeenstemming is met de beschikking. -/
  vermeldtOvereenstemming : Bool
  deriving DecidableEq, Repr

/-- Art. 1:25f lid 2, tweede zin: "Deze akte is in overeenstemming met de beschikking en vermeldt dit uitdrukkelijk." `beschikking`: de gegevens die de rechtbank vaststelde. -/
@[artikel "1:25f" 2]
def Vaststellingsakte.inOrde (a : Vaststellingsakte) (beschikking : List String) : Bool := a.gegevens == beschikking && a.vermeldtOvereenstemming

/-- **Eén gegeven te veel of te weinig, en de akte is niet in overeenstemming met de beschikking.** Klopt alles, dan moet dat er nog bij staan. -/
theorem art1_25f_lid2_letterlijk (gs : List String) (g : String) (v : Bool) :
    ({ gegevens := g :: gs, vermeldtOvereenstemming := v } : Vaststellingsakte).inOrde gs = false ∧ ({ gegevens := gs, vermeldtOvereenstemming := v } : Vaststellingsakte).inOrde (g :: gs) = false ∧
      ({ gegevens := gs, vermeldtOvereenstemming := v } : Vaststellingsakte).inOrde gs = v := by
  refine ⟨?_, ?_, by simp [Vaststellingsakte.inOrde]⟩ <;>
    simp only [Vaststellingsakte.inOrde, Bool.and_eq_false_iff, beq_eq_false_iff_ne] <;> left <;> intro h <;> simpa using congrArg List.length h

/-- Een akte over een geboorte in een Nederlands register. -/
@[artikel "1:25f" 2, artikel "1:28" 1, artikel "1:28" 2]
inductive Geboorteregisterakte where
  /-- Een geboorteakte die in deze gemeente is opgemaakt. `archiefBij`: is die gemeente opgeheven, de gemeente in wier archieven haar registers nu berusten (art. 1:24 lid 2). -/
  | opgemaaktIn (gemeente : String) (archiefBij : Option String := none)
  /-- Een akte van inschrijving van een buitenlandse geboorteakte (art. 1:25), of via art. 1:25g van een buitenlandse vaststelling. -/
  | ingeschrevenBuitenlandseAkte
  /-- De akte van inschrijving van een beschikking van art. 1:25c. -/
  | ingeschrevenVaststelling
  deriving DecidableEq, Repr

/-- Onder de ambtenaar van welke gemeente de akte berust: die waar zij is opgemaakt of, na opheffing, die van het archief; een akte van inschrijving altijd in Den Haag. -/
@[artikel "1:25" 1, artikel "1:25f" 2, artikel "1:28" 1]
def Geboorteregisterakte.gemeente : Geboorteregisterakte → String
  | .opgemaaktIn g archiefBij => archiefBij.getD g
  | _ => "'s-Gravenhage"

/-- **De akte berust bij de ambtenaar die er ook een afschrift van kan geven** (art. 1:23b): wie in het opgeheven Rozenburg is geboren, moet in Rotterdam zijn. -/
theorem art1_28_berust (balie g : String) (a : Option String) (op : Dag) :
    (art1_23b_berust balie g .ambtenaar none op a = true ↔ (Geboorteregisterakte.opgemaaktIn g a).gemeente = balie) ∧
      (Geboorteregisterakte.opgemaaktIn "Rozenburg" (some "Rotterdam")).gemeente = "Rotterdam" := by
  refine ⟨?_, rfl⟩
  show (balie == a.getD g && true && true) = true ↔ a.getD g = balie
  simp only [Bool.and_true, beq_iff_eq]
  exact eq_comm

/-- Art. 1:25f lid 2, eerste zin: de akte van een vaststelling "geldt als een akte van geboorte in de zin van artikel 19". Van een ingeschreven buitenlandse akte zegt de wet dat niet zo algemeen. -/
@[artikel "1:25f" 2]
def Geboorteregisterakte.alsStandakte : Geboorteregisterakte → Option Standakte
  | .opgemaaktIn .. | .ingeschrevenVaststelling => some .geboorte
  | .ingeschrevenBuitenlandseAkte => none

/-! ## Verklaring voor recht (art. 1:26–1:26e) -/

@[artikel "1:26" 1, artikel "1:26" 2]
inductive VerzoekerArt26 where
  /-- Wie een gerechtvaardigd belang heeft, voor een akte of uitspraak die op hem betrekking heeft. -/
  | betrokkeneMetBelang
  | ambtenaarBurgerlijkeStand
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:26 lid 1: wat de verklaring voor recht inhoudt: de buitenlandse akte of uitspraak is "overeenkomstig de plaatselijke voorschriften door een bevoegde instantie" opgemaakt of gedaan en "naar
zijn aard vatbaar [...] voor opneming in een Nederlands register". -/
@[artikel "1:26" 1]
def art1_26_grond (s : Buitenlandsstuk) (vatbaarVoorOpneming : Bool) : Bool := s.geldig && vatbaarVoorOpneming

/-- Art. 1:26: geeft de rechtbank de verklaring op dit verzoek? -/
@[artikel "1:26" 1, artikel "1:26" 2]
def art1_26_verklaring (v : VerzoekerArt26) (s : Buitenlandsstuk) (vatbaarVoorOpneming : Bool) : Bool := v != .ander && art1_26_grond s vatbaarVoorOpneming

/-- Art. 1:26d: het authentieke afschrift van de buitenlandse akte of uitspraak "kan worden verlangd" (`afschriftVerlangd`). "Artikel 986, derde en vierde lid" Rv geldt overeenkomstig: ook legalisatie
en vertaling van dat stuk, en bij gebreken eerst een gelegenheid tot aanvulling. Lid 2, over bewijs van de uitvoerbaarheid, geldt hier niet. -/
@[artikel "1:26d"]
def art1_26d_stukken (afschriftVerlangd : Bool) (verlangd : WetboekVanBurgerlijkeRechtsvordering.Stukeisen) (overgelegd : List WetboekVanBurgerlijkeRechtsvordering.Overgelegdstuk)
    (gelegenheidGehad : Bool) : WetboekVanBurgerlijkeRechtsvordering.Stukkenvervolg :=
  let genoeg := (overgelegd.filter (·.voldoet verlangd)).any fun s => s.soort == .beslissing && (s.authentiek || !afschriftVerlangd)
  WetboekVanBurgerlijkeRechtsvordering.art986_lid4_vervolg (genoeg || (!afschriftVerlangd && verlangd == {})) gelegenheidGehad

/-- **Verlangt de rechtbank een authentiek afschrift en is dat er niet, dan krijgt de verzoeker eerst de kans het alsnog te geven.** Verlangt zij niets, dan hoeft er niets: anders dan voor verlof tot
tenuitvoerlegging, waar het afschrift er altijd bij moet. -/
theorem art1_26d_afschrift (o : List WetboekVanBurgerlijkeRechtsvordering.Overgelegdstuk) (v : WetboekVanBurgerlijkeRechtsvordering.Stukeisen) (h : ∀ s ∈ o, s.authentiek = false) (b : Bool) :
    art1_26d_stukken true v o false = .gelegenheidTotAanvulling ∧ art1_26d_stukken true v o true = .onvoldoende ∧ art1_26d_stukken false {} o b = .voldoende ∧
      WetboekVanBurgerlijkeRechtsvordering.art986_stukken {} [] true = .onvoldoende ∧ art1_26d_stukken true {} [{ soort := .beslissing }] b = .voldoende := by
  have g : ((o.filter (·.voldoet v)).any fun s => s.soort == .beslissing && (s.authentiek || !true)) = false := by
    simp only [List.any_eq_false, List.mem_filter]
    intro s hs
    simp [h s hs.1]
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · simp only [art1_26d_stukken, g]; rfl
  · simp only [art1_26d_stukken, g]; rfl
  · simp [art1_26d_stukken, WetboekVanBurgerlijkeRechtsvordering.art986_lid4_vervolg]

/-- Wat de rechtbank bij haar beschikking tevens kan gelasten. -/
@[artikel "1:26a", artikel "1:26b"]
inductive NevenlastArt26 where
  /-- Art. 1:26a: een latere vermelding aan een akte in de Nederlandse registers (art. 1:24 lid 1). -/
  | latereVermelding
  /-- Art. 1:26b, eerste zin: inschrijving van de buitenlandse akte in Den Haag (art. 1:25). -/
  | inschrijvingInDenHaag
  /-- "alsmede de verbetering van de akte van inschrijving op grond van artikel 24, eerste lid". -/
  | verbeteringInschrijving
  /-- Art. 1:26b, tweede zin: "een last als bedoeld in artikel 25c": een vaststelling. -/
  | vaststellingArt25c
  /-- "alsmede een last tot verbetering [...] van de door de ambtenaar [...] op te maken akte". -/
  | verbeteringOpTeMakenAkte
  deriving DecidableEq, Repr

/-- De feiten voor een last bij de beschikking. -/
@[artikel "1:26a", artikel "1:26b"]
structure Lastsituatie where
  rechtbank : Rechtbank
  /-- Met betrekking tot de verzoeker staat een akte in de Nederlandse registers. -/
  akteInNederland : Bool
  /-- De in het buitenland opgemaakte akte, als die er is. -/
  buitenlandseAkte : Option (Buitenlandsstuk × Buitenlandseakte)
  /-- Die akte is "naar zijn aard vatbaar [...] voor opneming" (art. 1:26 lid 1). -/
  vatbaarVoorOpneming : Bool := true
  /-- "de Nederlandse openbare orde" verzet zich tegen inschrijving van die akte; dat telt bij een vaststelling van de geboorte (art. 1:25g lid 1). -/
  strijdMetOpenbareOrde : Bool := false
  buitenNederlandGeboren : Bool := true
  betrokkene : Aktebetrokkene
  dag : Dag
  deriving Repr

/-- Art. 1:26b: is er een akte die "daarvoor in aanmerking" komt? Dan kan zij na een last van de rechtbank volgens art. 1:25 worden ingeschreven, of volgens art. 1:25g als zij de geboorte vaststelt, en is
zij naar haar aard vatbaar voor opneming. -/
@[artikel "1:26b", artikel "1:25g" 1]
def Lastsituatie.inTeSchrijven (x : Lastsituatie) : Bool :=
  x.vatbaarVoorOpneming && x.buitenlandseAkte.any fun a =>
    (if a.2 == .geboortevaststelling then art1_25g_inschrijven a.1 true x.betrokkene .lastRechtbank x.dag x.strijdMetOpenbareOrde
      else art1_25_inschrijven a.1 a.2 x.betrokkene .lastRechtbank x.dag) != .niet

/-- Art. 1:26b, tweede zin: kan er een last van art. 1:25c komen? Dan is er geen geldige geboorteakte. -/
@[artikel "1:26b", artikel "1:25c" 1]
def Lastsituatie.vastTeStellen (x : Lastsituatie) : Bool :=
  x.buitenNederlandGeboren && !x.buitenlandseAkte.any (fun a => a.1.geldig && a.2 == .geboorte) && x.betrokkene.groepArt25c x.dag

/-- Art. 1:26a en 1:26b: wat de rechtbank "op verzoek of ambtshalve" tevens kan gelasten. Staat er een akte in Nederland: een latere vermelding, maar alleen "bij de [...] verklaring voor recht"
(`verklaring`). Staat er geen, dan kan alleen de rechtbank Den Haag iets gelasten: de buitenlandse akte inschrijven en verbeteren, of een vaststelling volgens art. 1:25c geven en de op te maken akte
laten verbeteren. Gekozen lezing: daarvoor is de verklaring niet nodig, want art. 1:26b zegt "bij haar beschikking" en niet "bij de verklaring voor recht"; de akte moet wel zelf in aanmerking komen. Andere
lezing: ook deze lasten volgen alleen op een verklaring. -/
@[artikel "1:26a", artikel "1:26b"]
def Lastsituatie.nevenlasten (x : Lastsituatie) (verklaring : Bool) : List NevenlastArt26 :=
  if x.akteInNederland then if verklaring then [.latereVermelding] else []
  else if x.rechtbank == .denHaag then
    (if x.inTeSchrijven then [.inschrijvingInDenHaag, .verbeteringInschrijving] else []) ++ (if x.vastTeStellen then [.vaststellingArt25c, .verbeteringOpTeMakenAkte] else [])
  else []

/-- **Is er geen enkele akte, dan valt er niets in te schrijven en kan alleen Den Haag de geboortegegevens vaststellen.** Weigert de rechtbank de verklaring, dan komt er ook geen latere vermelding. Met een
goede buitenlandse geboorteakte is het inschrijven, met een van een onbevoegde instantie weer vaststellen. -/
theorem art1_26b_geenAkte (r : Rechtbank) (b : Aktebetrokkene) (dag : Dag) (n : b.isOfWasNederlander = true) :
    let x : Lastsituatie := { rechtbank := .denHaag, akteInNederland := false, buitenlandseAkte := none, betrokkene := b, dag := dag }
    x.nevenlasten true = [.vaststellingArt25c, .verbeteringOpTeMakenAkte] ∧ (r ≠ .denHaag → { x with rechtbank := r }.nevenlasten true = []) ∧
      { x with buitenlandseAkte := some ({}, .geboorte) }.nevenlasten true = [.inschrijvingInDenHaag, .verbeteringInschrijving] ∧
      { x with buitenlandseAkte := some ({ bevoegdeInstantie := false }, .geboorte) }.nevenlasten true = [.vaststellingArt25c, .verbeteringOpTeMakenAkte] ∧
      { x with buitenNederlandGeboren := false }.nevenlasten true = [] ∧
      { x with rechtbank := r, akteInNederland := true }.nevenlasten true = [.latereVermelding] ∧ { x with rechtbank := r, akteInNederland := true }.nevenlasten false = [] := by
  refine ⟨?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp_all [Lastsituatie.nevenlasten, Lastsituatie.inTeSchrijven, Lastsituatie.vastTeStellen, art1_25_inschrijven, Buitenlandsstuk.geldig, Aktebetrokkene.groepArt25,
      Aktebetrokkene.groepArt25c]

/-- **Een huwelijksakte uit Las Vegas laat de rechtbank Den Haag gewoon inschrijven, en de ambtenaar moet dat dan doen.** Een buitenlandse vaststelling van de geboorte die in strijd is met de openbare orde
niet, en een akte die naar haar aard niet vatbaar is voor opneming ook niet, met of zonder verklaring. -/
theorem art1_26b_inAanmerking (soort : Buitenlandseakte) (b : Aktebetrokkene) (dag : Dag) (n : b.isOfWasNederlander = true) (v : Bool) :
    let x : Lastsituatie := { rechtbank := .denHaag, akteInNederland := false, buitenlandseAkte := some ({}, soort), betrokkene := b, dag := dag }
    (x.nevenlasten v).contains .inschrijvingInDenHaag = true ∧ art1_25_inschrijven {} soort b .lastRechtbank dag = .moet ∧
      (({ x with strijdMetOpenbareOrde := true }.nevenlasten v).contains .inschrijvingInDenHaag = false ↔ soort = .geboortevaststelling) ∧
      ({ x with vatbaarVoorOpneming := false }.nevenlasten v).contains .inschrijvingInDenHaag = false := by
  cases soort <;> simp [Lastsituatie.nevenlasten, Lastsituatie.inTeSchrijven, Lastsituatie.vastTeStellen, art1_25g_inschrijven, art1_25_inschrijven, Buitenlandsstuk.geldig,
    Aktebetrokkene.groepArt25, Aktebetrokkene.groepArt25c, n]

/-- Art. 1:26e: naar de ambtenaren van welke gemeenten de griffier een afschrift stuurt: die in wiens register de akte staat "waaraan een latere vermelding [...] moet worden toegevoegd" (`gemeente`), en
bij een last tot inschrijving die van Den Haag. -/
@[artikel "1:26e"]
def art1_26e_naar (gemeente : String) (gelast : List NevenlastArt26) : List String :=
  (if gelast.contains .latereVermelding then [gemeente] else []) ++ (if gelast.contains .inschrijvingInDenHaag then ["'s-Gravenhage"] else [])

/-- **De beschikking gaat naar de gemeente die er iets mee moet**: bij een latere vermelding die van de akte, bij een inschrijving Den Haag. -/
theorem art1_26e_waarheen (g : String) (x : Lastsituatie) (v : Bool) :
    art1_26e_naar g [.latereVermelding] = [g] ∧ art1_26e_naar g [.inschrijvingInDenHaag, .verbeteringInschrijving] = ["'s-Gravenhage"] ∧
      ((x.nevenlasten v).contains .latereVermelding = true → x.akteInNederland = true ∧ v = true) := by
  refine ⟨rfl, rfl, ?_⟩
  unfold Lastsituatie.nevenlasten
  cases x.akteInNederland <;> cases v <;> cases x.inTeSchrijven <;> cases x.vastTeStellen <;> simp <;> split <;> simp

/-! ## Naar de rechter na een weigering (art. 1:27–1:27b) -/

/-- Wat de ambtenaar weigert. -/
@[artikel "1:27"]
inductive Standweigering where
  | akteOpmaken
  | latereVermelding
  /-- Meewerken "in het geval van stuiting" van een huwelijk of geregistreerd partnerschap. -/
  | verrichtingBijStuiting
  | afschriftOfUittreksel
  | andereVerrichting
  deriving DecidableEq, Repr

/-- Art. 1:27: "buiten het geval van stuiting van het huwelijk of het geregistreerd partnerschap en dat van afgifte van een afschrift of een uittreksel". -/
@[artikel "1:27"]
def Standweigering.onderArt27 : Standweigering → Bool
  | .verrichtingBijStuiting | .afschriftOfUittreksel => false
  | _ => true

/-- Een verzoek aan de rechtbank na een weigering. -/
@[artikel "1:27"]
structure Weigeringsverzoek where
  doorBelanghebbendePartij : Bool := true
  tegen : Standweigering
  /-- De gemeente waar de ambtenaar zijn standplaats heeft. -/
  standplaats : Gemeente
  rechtbank : Rechtbank
  /-- De dag waarop het besluit is verzonden. -/
  verzonden : Dag
  verzoek : Dag
  deriving DecidableEq, Repr

/-- Art. 1:27: door wie, waarover, waar en wanneer: een belanghebbende partij, "binnen zes weken na de verzending van dat besluit", bij "de rechtbank binnen het rechtsgebied waar de standplaats [...] is
gelegen". Voor de verzending is er nog geen besluit om tegen op te komen. -/
@[artikel "1:27"]
def Weigeringsverzoek.goedIngediend (w : Weigeringsverzoek) : Bool :=
  w.doorBelanghebbendePartij && w.tegen.onderArt27 && w.rechtbank.omvat w.standplaats && decide (w.verzonden ≤ w.verzoek) &&
    (AlgemeneTermijnenwet.einddag w.verzonden (.weken 6)).any fun e => decide (w.verzoek ≤ e)

/-- Art. 1:27: is het verzoek ontvankelijk? De weigering steunt op "artikel 18c of 20c"; dat zijn de gronden waarbij art. 1:18c lid 3 een mededeling vraagt. -/
@[artikel "1:27", artikel "1:18c" 3]
def art1_27_ontvankelijk (gronden : List Akteweigering) (w : Weigeringsverzoek) : Bool := gronden.any (·.mededelingNodig) && w.goedIngediend

/-- **Naar de verkeerde rechtbank, een dag te laat of voor de verzending: dan komt het verzoek er niet door.** Besluit verzonden op maandag 5 januari 2026 in Utrecht. Ook niet als het om een stuiting of een
afschrift gaat, of als de ambtenaar alleen weigerde omdat hij zelf partij was (art. 1:18a lid 5). -/
theorem art1_27_waarEnWanneer :
    let w : Weigeringsverzoek :=
      { tegen := .akteOpmaken, standplaats := ⟨"Utrecht", .utrecht⟩, rechtbank := .middenNederland, verzonden := Datum.nr ⟨2026, 1, 5⟩, verzoek := Datum.nr ⟨2026, 2, 16⟩ }
    let mag := art1_27_ontvankelijk [.nietOvergelegd]
    mag w = true ∧ mag { w with rechtbank := .amsterdam } = false ∧ mag { w with verzoek := Datum.nr ⟨2026, 2, 17⟩ } = false ∧ mag { w with verzoek := Datum.nr ⟨2026, 1, 4⟩ } = false ∧
      mag { w with doorBelanghebbendePartij := false } = false ∧ mag { w with tegen := .verrichtingBijStuiting } = false ∧ mag { w with tegen := .afschriftOfUittreksel } = false ∧
      mag { w with tegen := .latereVermelding } = true ∧ mag { w with tegen := .andereVerrichting } = true ∧
      art1_27_ontvankelijk [.eigenZaak] w = false ∧ art1_27_ontvankelijk [.openbareOrde] w = true := by decide +kernel

/-- **Op de dag van verzending kan het verzoek al worden gedaan**: dan is er een besluit. -/
theorem art1_27_zelfdeDag :
    ({ tegen := .akteOpmaken, standplaats := ⟨"Utrecht", .utrecht⟩, rechtbank := .middenNederland, verzonden := Datum.nr ⟨2026, 1, 5⟩, verzoek := Datum.nr ⟨2026, 1, 5⟩ } :
      Weigeringsverzoek).goedIngediend = true := by decide +kernel

/-- Art. 1:27a: bij de beschikking over de weigering kan de rechtbank "op verzoek van een belanghebbende partij of ambtshalve" ook een verklaring van art. 1:26 geven, "alsmede een last als bedoeld in
artikel 26a, onderscheidenlijk artikel 26b". Uitkomst: de verklaring over het stuk `s`, en de lasten. Gekozen lezing: ook hier geeft alleen de rechtbank Den Haag een last van art. 1:26b, zoals dat artikel
zegt. Andere lezing: elke rechtbank die over de weigering oordeelt, kan het, want art. 1:27a zegt "De rechtbank". -/
@[artikel "1:27a"]
def art1_27a_tevens (s : Buitenlandsstuk) (vatbaarVoorOpneming : Bool) (x : Lastsituatie) : Bool × List NevenlastArt26 :=
  let verklaring := art1_26_grond s vatbaarVoorOpneming
  (verklaring, x.nevenlasten verklaring)

/-- **Loopt er al een zaak over een weigering, dan is voor de verklaring geen apart verzoek nodig**: de rechter kan haar uit zichzelf geven, terwijl art. 1:26 om een verzoeker met belang vraagt. De latere
vermelding volgt dan ook hier alleen op de verklaring. Zonder akte in Nederland kan een andere rechtbank dan Den Haag niets gelasten (gekozen lezing). -/
theorem art1_27a_ambtshalve (s : Buitenlandsstuk) (x : Lastsituatie) (h : x.akteInNederland = true) :
    (art1_27a_tevens s true x).1 = s.geldig ∧ art1_26_verklaring .ander s true = false ∧ (art1_27a_tevens s false x).2 = [] ∧
      (s.geldig = true → (art1_27a_tevens s true x).2 = [.latereVermelding]) ∧ (art1_27a_tevens s true { x with akteInNederland := false, rechtbank := .middenNederland }).2 = [] := by
  refine ⟨by simp [art1_27a_tevens, art1_26_grond], by simp [art1_26_verklaring], by simp [art1_27a_tevens, art1_26_grond, Lastsituatie.nevenlasten, h], fun g => ?_, rfl⟩
  simp [art1_27a_tevens, art1_26_grond, Lastsituatie.nevenlasten, h, g]

/-- Wie een afschrift van de beschikking krijgt. -/
@[artikel "1:27b"]
inductive Beschikkingsontvanger where
  | partij (wie : Nat)
  | ambtenaar (gemeente : String)
  deriving DecidableEq, Repr

/-- Art. 1:27b: de griffier stuurt een afschrift "aan de belanghebbende partijen en aan de ambtenaar van de burgerlijke stand". -/
@[artikel "1:27b"]
def art1_27b_ontvangers (belanghebbendePartijen : List Nat) (gemeente : String) : List Beschikkingsontvanger := belanghebbendePartijen.map .partij ++ [.ambtenaar gemeente]

/-- **Na een zaak over een weigering krijgt iedere belanghebbende partij de beschikking, en de ambtenaar ook**, wat er ook is beslist. Na een zaak van art. 1:26 krijgt een ambtenaar haar alleen als hij
er iets mee moet (art. 1:26e). -/
theorem art1_27b_iedereen (ps : List Nat) (p : Nat) (g : String) :
    (.partij p ∈ art1_27b_ontvangers ps g ↔ p ∈ ps) ∧ .ambtenaar g ∈ art1_27b_ontvangers ps g ∧ art1_26e_naar g [] = [] := by
  simp [art1_27b_ontvangers, art1_26e_naar]

/-! ## Wijziging van het geslacht (art. 1:28–1:28c) -/

/-- Wat de deskundige in zijn verklaring vermeldt (art. 1:28a lid 2). -/
@[artikel "1:28a" 1, artikel "1:28a" 2]
structure Deskundigenverklaring where
  afgegeven : Datum
  /-- Lid 1: hij is "bij of krachtens algemene maatregel van bestuur" aangewezen. -/
  aangewezen : Bool := true
  /-- De betrokkene heeft tegenover hem verklaard tot het andere geslacht te behoren. -/
  overtuigingVerklaard : Bool := true
  /-- Hij heeft er blijk van gegeven de voorlichting over reikwijdte en betekenis te hebben begrepen. -/
  voorlichtingBegrepen : Bool := true
  /-- Hij blijft de wijziging "weloverwogen" wensen. -/
  weloverwogen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:28a lid 2: staat alles erin wat de verklaring moet vermelden? -/
@[artikel "1:28a" 2]
def Deskundigenverklaring.volledig (v : Deskundigenverklaring) : Bool := v.overtuigingVerklaard && v.voorlichtingBegrepen && v.weloverwogen

/-- Art. 1:28a lid 2, tweede zin: de deskundige geeft de verklaring niet af "indien hij gegronde reden heeft om aan de gegrondheid van bedoelde overtuiging te twijfelen". `none`: geen verklaring. -/
@[artikel "1:28a" 2]
def Deskundigenverklaring.afgeven (v : Deskundigenverklaring) (gegrondeTwijfel : Bool) : Option Deskundigenverklaring := if v.volledig && !gegrondeTwijfel then some v else none

/-- Een aangifte tot wijziging van de vermelding van het geslacht. -/
@[artikel "1:28" 1, artikel "1:28" 3, artikel "1:28a" 1]
structure Geslachtsaangifte where
  geboren : Datum
  aangifte : Datum
  /-- De overtuiging tot het andere geslacht te behoren dan in de geboorteakte staat. -/
  overtuiging : Bool := true
  /-- De gemeente bij de ambtenaar waarvan hij aangifte doet. -/
  gedaanIn : String
  /-- Lid 1 en 2: zijn geboorteakte of akte van inschrijving in de Nederlandse registers; `none`: die is er niet. -/
  akte : Option Geboorteregisterakte
  /-- Er is een geboorteakte die buiten Nederland is opgemaakt. Is er nergens een akte, dan moet de rechtbank Den Haag eerst de gegevens vaststellen (art. 1:25c). -/
  buitenlandseGeboorteakte : Bool := false
  nederlander : Bool := true
  /-- Lid 3: zonder Nederlandse nationaliteit: woont in Nederland sinds deze dag, onafgebroken. -/
  woontInNederlandSinds : Option Dag := none
  /-- Lid 3: heeft sinds deze dag, onafgebroken, een rechtsgeldige verblijfstitel. -/
  verblijfstitelSinds : Option Dag := none
  /-- Lid 3, tweede zin: er is een afschrift van de geboorteakte overgelegd. -/
  afschriftGeboorteakte : Bool := false
  deskundigenverklaring : Option Deskundigenverklaring := none
  deriving DecidableEq, Repr

/-- Art. 1:28 lid 1: bij de ambtenaar van welke gemeente de aangifte hoort: die "onder wie de desbetreffende akte berust", en zonder akte in Nederland die van Den Haag. Lid 2 rekent een akte van
inschrijving mee. -/
@[artikel "1:28" 1, artikel "1:28" 2]
def Geslachtsaangifte.ambtenaarIn (g : Geslachtsaangifte) : String := (g.akte.map (·.gemeente)).getD "'s-Gravenhage"

/-- Art. 1:28 lid 1 en 3: kan hij aangifte doen? Vanaf zestien jaar. Wie geen Nederlander is, alleen "indien hij gedurende een tijdvak van ten minste één jaar, onmiddellijk voorafgaande aan de aangifte,
woonplaats in Nederland heeft en een rechtsgeldige verblijfstitel heeft". Gekozen lezing: het jaar geldt voor de woonplaats én de verblijfstitel. Andere lezing: de titel hoeft er alleen op de dag van
de aangifte te zijn. -/
@[artikel "1:28" 1, artikel "1:28" 3]
def Geslachtsaangifte.bevoegd (g : Geslachtsaangifte) : Bool :=
  let eenJaar (sinds : Option Dag) := sinds.any fun d => decide (Kalender.jarenLater d 1 ≤ g.aangifte.nr)
  g.overtuiging && g.geboren.leeftijdBereikt g.aangifte 16 && (g.nederlander || (eenJaar g.woontInNederlandSinds && eenJaar g.verblijfstitelSinds))

/-- **Wie hier drie jaar woont maar pas gisteren een verblijfstitel kreeg, kan nog geen aangifte doen** (gekozen lezing); het omgekeerde evenmin. Wie op de dag van de aangifte precies een jaar
beide heeft, kan het wel. -/
theorem art1_28_lid3_eenJaar (g : Geslachtsaangifte) (n : g.nederlander = false) (d : Dag) (h : g.aangifte.nr < Kalender.jarenLater d 1) :
    { g with verblijfstitelSinds := some d }.bevoegd = false ∧ { g with woontInNederlandSinds := some d }.bevoegd = false ∧ { g with verblijfstitelSinds := none }.bevoegd = false ∧
      (g.overtuiging = true → g.geboren.leeftijdBereikt g.aangifte 16 = true → ∀ s, Kalender.jarenLater s 1 = g.aangifte.nr →
        { g with verblijfstitelSinds := some s, woontInNederlandSinds := some s }.bevoegd = true) := by
  refine ⟨by simp [Geslachtsaangifte.bevoegd, n, Nat.not_le.2 h], by simp [Geslachtsaangifte.bevoegd, n, Nat.not_le.2 h], by simp [Geslachtsaangifte.bevoegd, n], fun o l s e => ?_⟩
  simp [Geslachtsaangifte.bevoegd, o, l, e]

/-- **Op zijn zestiende verjaardag kan een Nederlander aangifte doen, een dag eerder niet.** Een vreemdeling die op 10 februari 2025 een verblijfstitel kreeg en hier al langer woont, kan het vanaf 10
februari 2026. -/
theorem art1_28_vanafWelkeDag :
    let g (op : Datum) : Geslachtsaangifte := { geboren := ⟨2010, 2, 10⟩, aangifte := op, gedaanIn := "Utrecht", akte := some (.opgemaaktIn "Utrecht") }
    let v (op : Datum) := { g op with nederlander := false, woontInNederlandSinds := some 0, verblijfstitelSinds := some (Datum.nr ⟨2025, 2, 10⟩) }
    (g ⟨2026, 2, 9⟩).bevoegd = false ∧ (g ⟨2026, 2, 10⟩).bevoegd = true ∧ { v ⟨2026, 2, 9⟩ with geboren := ⟨2000, 1, 1⟩ }.bevoegd = false ∧ (v ⟨2026, 2, 10⟩).bevoegd = true := by
  decide +kernel

/-- Waarvoor een minderjarige bekwaam kan zijn rond de aangifte (art. 1:28 lid 4). -/
@[artikel "1:28" 4]
inductive Aangiftehandeling where
  | aangifteVoorZichzelf
  | aangifteVoorAnder
  /-- "om ter zake in en buiten rechte op te treden" -/
  | optredenInRechte
  | optredenBuitenRechte
  deriving DecidableEq, Repr

/-- Art. 1:28 lid 4: "De minderjarige van zestien jaar of ouder is bekwaam tot het doen van [...] aangifte ten behoeve van zichzelf, alsmede om ter zake in en buiten rechte op te treden." `false` zegt
alleen dat dit lid hem niet bekwaam maakt; wie meerderjarig is, ook door een verklaring van art. 1:253ha, heeft het niet nodig. -/
@[artikel "1:28" 4]
def art1_28_lid4_bekwaam (geboren op : Datum) (h : Aangiftehandeling) (meerderjarigVerklaard : Bool := false) : Bool :=
  art1_233_minderjarig geboren op meerderjarigVerklaard && geboren.leeftijdBereikt op 16 && h != .aangifteVoorAnder

/-- **Een minderjarige die aangifte kan doen, kan dat zonder zijn ouders, en ook zelf naar de rechter als de ambtenaar weigert.** Voor een ander kan hij het op grond van dit lid niet. Wie meerderjarig is
verklaard, valt niet onder het lid. -/
theorem art1_28_lid4_zonderOuders (g : Geslachtsaangifte) (m : art1_233_minderjarig g.geboren g.aangifte = true) (b : g.bevoegd = true) (h : Aangiftehandeling) :
    (art1_28_lid4_bekwaam g.geboren g.aangifte h = true ↔ h ≠ .aangifteVoorAnder) ∧ art1_28_lid4_bekwaam g.geboren g.aangifte h true = false := by
  simp only [Geslachtsaangifte.bevoegd, Bool.and_eq_true] at b
  refine ⟨by simp [art1_28_lid4_bekwaam, m, b.1.2], by simp [art1_28_lid4_bekwaam, art1_233_minderjarig]⟩

/-- Art. 1:28a lid 1 en 2: is de verklaring in orde? Van een aangewezen deskundige, volledig, en "afgegeven ten hoogste zes maanden voor de datum van de aangifte", teruggerekend vanaf de aangifte. -/
@[artikel "1:28a" 1, artikel "1:28a" 2]
def Geslachtsaangifte.verklaringInOrde (g : Geslachtsaangifte) : Bool :=
  g.deskundigenverklaring.any fun v => v.aangewezen && v.volledig && decide (v.afgegeven.nr ≤ g.aangifte.nr) && decide (Kalender.maandenEerder g.aangifte.nr 6 ≤ v.afgegeven.nr)

/-- Art. 1:28 lid 3 en 1:28b lid 1: voegt de ambtenaar de vermelding toe? De aangifte is bevoegd en bij de juiste ambtenaar gedaan, de verklaring is in orde, en wie geen Nederlander is heeft een
afschrift van zijn geboorteakte overgelegd. Er moet ook een "akte van geboorte" zijn om de vermelding aan toe te voegen, hier of in het buitenland. -/
@[artikel "1:28" 1, artikel "1:28" 3, artikel "1:28b" 1]
def Geslachtsaangifte.vermelden (g : Geslachtsaangifte) : Bool :=
  g.bevoegd && g.gedaanIn == g.ambtenaarIn && (g.akte.isSome || g.buitenlandseGeboorteakte) && (g.nederlander || g.afschriftGeboorteakte) && g.verklaringInOrde

/-- **Zonder deskundige gaat het niet**, en onder de zestien nooit. -/
theorem art1_28_deskundige (g : Geslachtsaangifte) (h : g.deskundigenverklaring = none ∨ g.geboren.leeftijdBereikt g.aangifte 16 = false) :
    g.vermelden = false := by
  rcases h with h | h <;> simp [Geslachtsaangifte.vermelden, Geslachtsaangifte.verklaringInOrde, Geslachtsaangifte.bevoegd, h]

/-- **De verklaring mag zes maanden oud zijn, teruggerekend vanaf de aangifte.** Bij een aangifte op 9 februari is een verklaring van 9 augustus op tijd en een van 8 augustus niet. Bij een aangifte op 31
augustus 2023 is 28 februari de uiterste dag. Een verklaring van de dag zelf telt, een van na de aangifte niet. -/
theorem art1_28a_zesMaanden :
    let oud (aangifte afgegeven : Datum) := (
      { geboren := ⟨2000, 1, 1⟩, aangifte, gedaanIn := "Utrecht", akte := some (.opgemaaktIn "Utrecht"), deskundigenverklaring := some { afgegeven } } : Geslachtsaangifte).vermelden
    oud ⟨2024, 2, 9⟩ ⟨2023, 8, 9⟩ = true ∧ oud ⟨2024, 2, 9⟩ ⟨2023, 8, 8⟩ = false ∧ oud ⟨2023, 8, 31⟩ ⟨2023, 2, 28⟩ = true ∧ oud ⟨2023, 8, 31⟩ ⟨2023, 2, 27⟩ = false ∧
      oud ⟨2024, 2, 9⟩ ⟨2024, 2, 10⟩ = false ∧ oud ⟨2024, 2, 9⟩ ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- **Twijfelt de deskundige met reden, dan komt er geen verklaring en dus geen wijziging.** Ook een verklaring waarin een van de drie punten ontbreekt, of van iemand die niet is aangewezen, helpt niet. -/
theorem art1_28a_lid2_twijfel (g : Geslachtsaangifte) (v : Deskundigenverklaring) :
    v.afgeven true = none ∧ { g with deskundigenverklaring := v.afgeven true }.vermelden = false ∧ (v.volledig = false → { g with deskundigenverklaring := some v }.vermelden = false) ∧
      { g with deskundigenverklaring := some { v with aangewezen := false } }.vermelden = false ∧ (v.volledig = true → v.afgeven false = some v) ∧
      { v with weloverwogen := false }.volledig = false ∧ { v with voorlichtingBegrepen := false }.volledig = false ∧ { v with overtuigingVerklaard := false }.volledig = false := by
  refine ⟨by simp [Deskundigenverklaring.afgeven], by simp [Deskundigenverklaring.afgeven, Geslachtsaangifte.vermelden, Geslachtsaangifte.verklaringInOrde],
    fun h => by simp [Geslachtsaangifte.vermelden, Geslachtsaangifte.verklaringInOrde, h], by simp [Geslachtsaangifte.vermelden, Geslachtsaangifte.verklaringInOrde],
    fun h => by simp [Deskundigenverklaring.afgeven, h], ?_, ?_, ?_⟩ <;> simp [Deskundigenverklaring.volledig]

/-- **Wie geen Nederlander is, moet een afschrift van zijn geboorteakte meenemen** (lid 3, tweede zin); een Nederlander niet. -/
theorem art1_28_lid3_afschrift (g : Geslachtsaangifte) :
    (g.nederlander = false → { g with afschriftGeboorteakte := false }.vermelden = false) ∧
      (g.nederlander = true → { g with afschriftGeboorteakte := false }.vermelden = { g with afschriftGeboorteakte := true }.vermelden) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [Geslachtsaangifte.vermelden, h] <;> rfl

/-- Art. 1:28b lid 3: staat de geboorteakte niet in Nederland ("het geval bedoeld in artikel 28, eerste lid, tweede zin"), dan schrijft de Haagse ambtenaar haar "tevens" in. -/
@[artikel "1:28b" 3, artikel "1:28" 2]
def Geslachtsaangifte.inschrijvenInDenHaag (g : Geslachtsaangifte) : Bool := g.vermelden && g.akte.isNone

/-- **Wie al een akte van inschrijving in Den Haag heeft, doet daar aangifte maar krijgt geen tweede inschrijving**: die akte telt volgens lid 2 als geboorteakte. Wie in Utrecht is geboren, gaat naar Utrecht;
wie alleen een buitenlandse akte heeft, gaat naar Den Haag en wordt ingeschreven. Is er nergens een akte, dan valt er niets te vermelden of in te schrijven. -/
theorem art1_28_lid2_ambtenaar (g : Geslachtsaangifte) :
    { g with akte := some .ingeschrevenBuitenlandseAkte }.ambtenaarIn = "'s-Gravenhage" ∧ { g with akte := some .ingeschrevenVaststelling }.ambtenaarIn = "'s-Gravenhage" ∧
      { g with akte := some .ingeschrevenBuitenlandseAkte }.inschrijvenInDenHaag = false ∧ { g with akte := some (.opgemaaktIn "Utrecht") }.ambtenaarIn = "Utrecht" ∧
      { g with akte := some (.opgemaaktIn "Utrecht"), gedaanIn := "Zwolle" }.vermelden = false ∧ { g with akte := none }.ambtenaarIn = "'s-Gravenhage" ∧
      { g with akte := none }.inschrijvenInDenHaag = { g with akte := none }.vermelden ∧ { g with akte := none, buitenlandseGeboorteakte := false }.vermelden = false ∧
      Geboorteregisterakte.ingeschrevenVaststelling.alsStandakte = some .geboorte ∧ Geboorteregisterakte.ingeschrevenBuitenlandseAkte.alsStandakte = none := by
  refine ⟨rfl, rfl, by simp [Geslachtsaangifte.inschrijvenInDenHaag], rfl, ?_, rfl, by simp [Geslachtsaangifte.inschrijvenInDenHaag], by simp [Geslachtsaangifte.vermelden], rfl, rfl⟩
  have h : ({ g with akte := some (.opgemaaktIn "Utrecht"), gedaanIn := "Zwolle" } : Geslachtsaangifte).ambtenaarIn = "Utrecht" := rfl
  simp only [Geslachtsaangifte.vermelden, h]
  simp

/-- **Wie in het opgeheven Rozenburg is geboren, doet aangifte in Rotterdam, waar zijn akte nu berust.** Aangifte "in Rozenburg" leidt tot niets. -/
theorem art1_28_opgehevenGemeente :
    let g (balie : String) : Geslachtsaangifte :=
      { geboren := ⟨1980, 1, 1⟩, aangifte := ⟨2026, 2, 9⟩, gedaanIn := balie, akte := some (.opgemaaktIn "Rozenburg" "Rotterdam"), deskundigenverklaring := some { afgegeven := ⟨2026, 1, 5⟩ } }
    (g "Rotterdam").vermelden = true ∧ (g "Rozenburg").vermelden = false := by decide +kernel

/-- Art. 1:28b lid 1, tweede zin: "Artikel 27 is van overeenkomstige toepassing": weigert de ambtenaar de wijziging van het geslacht, dan kan de betrokkene naar de rechtbank, met de termijn en de rechtbank
van art. 1:27. De weigering hoeft hier niet op art. 1:18c of 1:20c te steunen. -/
@[artikel "1:28b" 1]
def art1_28b_lid1_ontvankelijk (w : Weigeringsverzoek) : Bool := w.tegen == .latereVermelding && w.goedIngediend

/-- **Tegen de weigering van een geslachtswijziging staat dezelfde weg naar de rechter open als tegen een andere weigering**, ook als de ambtenaar geen grond van art. 1:18c noemt. -/
theorem art1_28b_lid1_zoalsArt27 (w : Weigeringsverzoek) (h : w.tegen = .latereVermelding) :
    art1_28b_lid1_ontvankelijk w = art1_27_ontvankelijk [.ongenoegzaam] w ∧ art1_27_ontvankelijk [] w = false := by
  simp [art1_28b_lid1_ontvankelijk, art1_27_ontvankelijk, h, Akteweigering.mededelingNodig]

/-- Art. 1:28c lid 1: een wijziging werkt "vanaf de dag waarop de ambtenaar [...] aan de akte van geboorte een latere vermelding van wijziging van het geslacht toevoegt" (`vermeld`). "Dit tijdstip geldt
eveneens voor de wijziging van de voornamen." -/
@[artikel "1:28c" 1]
def art1_28c_lid1_geldt {α : Type} (oud nieuw : α) (vermeld op : Dag) : α := if op < vermeld then oud else nieuw

/-- Art. 1:28b lid 2 en 1:28c lid 1: de voornamen op een dag. Voegt de ambtenaar na de aangifte de vermelding toe (op de dag `vermeld`), dan "kan" hij "desverzocht" ook de voornamen wijzigen (`verzocht`:
de gevraagde voornamen, `[]` als er niets is gevraagd; `werktMee`: hij doet het). -/
@[artikel "1:28b" 2, artikel "1:28c" 1]
def Geslachtsaangifte.voornamen (g : Geslachtsaangifte) (oud verzocht : List String) (werktMee : Bool) (vermeld op : Dag) : List String :=
  if g.vermelden && werktMee && decide (g.aangifte.nr ≤ vermeld) && !verzocht.isEmpty then art1_28c_lid1_geldt oud verzocht vermeld op else oud

/-- **De voornamen veranderen alleen op verzoek, en op dezelfde dag als het geslacht**, zonder rechter en zonder de drie maanden die art. 1:4 lid 4 vraagt. Zonder geldige aangifte, of voor de aangifte,
verandert er niets. -/
theorem art1_28b_lid2_voornamen (g : Geslachtsaangifte) (h : g.vermelden = true) (oud nieuw : List String) (k : nieuw ≠ []) (v op : Dag) (w : Bool) :
    (g.aangifte.nr ≤ v → g.voornamen oud nieuw true v v = nieuw) ∧ (op < v → g.voornamen oud nieuw w v op = oud) ∧ (op < g.aangifte.nr → g.voornamen oud nieuw w v op = oud) ∧
      g.voornamen oud [] w v op = oud ∧ g.voornamen oud nieuw false v op = oud ∧ { g with deskundigenverklaring := none }.voornamen oud nieuw w v op = oud := by
  have n : ({ g with deskundigenverklaring := none } : Geslachtsaangifte).vermelden = false := art1_28_deskundige _ (.inl rfl)
  refine ⟨fun a => by simp [Geslachtsaangifte.voornamen, art1_28c_lid1_geldt, h, a, k], fun l => by simp [Geslachtsaangifte.voornamen, art1_28c_lid1_geldt, l], fun l => ?_,
    by simp [Geslachtsaangifte.voornamen], by simp [Geslachtsaangifte.voornamen], by simp [Geslachtsaangifte.voornamen, n]⟩
  unfold Geslachtsaangifte.voornamen
  split
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    simp [art1_28c_lid1_geldt, Nat.lt_of_lt_of_le l c.1.2]
  · rfl

/-- Art. 1:28c lid 1 en 3: het geslacht waarmee Boek 1 op een dag rekent. Baart de betrokkene na de wijziging een kind (`afstammingNaBaren`), dan gaat titel 11 "en hetgeen daaruit voortvloeit" uit van
"het geslacht dat deze voor de wijziging had". -/
@[artikel "1:28c" 1, artikel "1:28c" 3]
def art1_28c_geslacht (oud nieuw : Geslachtsvermelding) (vermeld op : Dag) (afstammingNaBaren : Bool) : Geslachtsvermelding :=
  if afstammingNaBaren then oud else art1_28c_lid1_geldt oud nieuw vermeld op

/-- Art. 1:198 lid 1 en 1:199, aanhef: "Moeder van een kind is de vrouw" en "Vader van een kind is de man". Baren maakt alleen een vrouw ouder, tot moeder (art. 1:198 lid 1 onder a). `none`: deze grond
maakt iemand met dit geslacht geen ouder; van iemand van wie het geslacht niet is vastgesteld, zegt de tekst het niet. -/
@[artikel "1:198" 1, artikel "1:199"]
def Oudergrond.rol (g : Oudergrond) : Geslachtsvermelding → Option Ouderrol
  | .vrouw => some .moeder
  | .man => if g == .baring then none else some .vader
  | .nietVastgesteld => none

/-- Art. 1:28c lid 2 en 3: is de betrokkene moeder of vader door een betrekking die op `ontstaan` is ontstaan? Het geslacht van die dag beslist, bij baren dat van voor de wijziging. Een latere wijziging
laat "de [...] bestaande familierechtelijke betrekkingen" en de rechten daaruit "onverlet". -/
@[artikel "1:28c" 2, artikel "1:28c" 3, artikel "1:198" 1, artikel "1:199"]
def art1_28c_ouderrol (oud nieuw : Geslachtsvermelding) (vermeld ontstaan : Dag) (g : Oudergrond) : Option Ouderrol :=
  g.rol (art1_28c_geslacht oud nieuw vermeld ontstaan (g == .baring))

/-- **Een man die een kind baart, is voor de afstamming de moeder** (lid 3 met art. 1:198 lid 1 onder a). Zonder lid 3 was hij van dat kind geen ouder, want baren maakt alleen "de vrouw" moeder. -/
theorem art1_28c_barendeMan (v op : Dag) (h : v ≤ op) :
    art1_28c_ouderrol .vrouw .man v op .baring = some .moeder ∧ Oudergrond.baring.rol (art1_28c_geslacht .vrouw .man v op false) = none := by
  simp [art1_28c_ouderrol, art1_28c_geslacht, art1_28c_lid1_geldt, Oudergrond.rol, Nat.not_lt.2 h]

/-- **Een vader die van geslacht verandert, blijft de vader van de kinderen die hij al had** (lid 2). Een kind dat zij daarna erkent, krijgt een moeder. -/
theorem art1_28c_lid2_blijftVader (nieuw : Geslachtsvermelding) (vermeld ontstaan : Dag) (g : Oudergrond) (b : g ≠ .baring) :
    (ontstaan < vermeld → art1_28c_ouderrol .man nieuw vermeld ontstaan g = some .vader) ∧ (vermeld ≤ ontstaan → art1_28c_ouderrol .man .vrouw vermeld ontstaan g = some .moeder) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [art1_28c_ouderrol, art1_28c_geslacht, art1_28c_lid1_geldt, Oudergrond.rol, h, b]
  · simp [art1_28c_ouderrol, art1_28c_geslacht, art1_28c_lid1_geldt, Oudergrond.rol, Nat.not_lt.2 h, b]

/-! ## De Commissie van advies (art. 1:29–1:29f) -/

/-- Uit welke kring een lid komt. -/
@[artikel "1:29a" 2]
inductive Commissiekring where
  | rechterlijkeMacht
  | wetenschap
  | burgerlijkeStand
  | basisregistratiePersonen
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:29a lid 1 en 2: negen tot en met vijftien leden, met de voorgeschreven kringen. -/
@[artikel "1:29", artikel "1:29a" 1, artikel "1:29a" 2]
def art1_29a_samenstelling (leden : List Commissiekring) : Bool :=
  decide (9 ≤ leden.length) && decide (leden.length ≤ 15) && decide (1 ≤ leden.count .rechterlijkeMacht) && decide (1 ≤ leden.count .wetenschap) &&
    decide (2 ≤ leden.count .burgerlijkeStand) && decide (2 ≤ leden.count .basisregistratiePersonen)

/-- **Zes leden vullen de verplichte kringen, maar zijn te weinig voor een Commissie**; met drie anderen erbij is het genoeg, met tien te veel. -/
theorem art1_29a_aantal :
    let kern : List Commissiekring := [.rechterlijkeMacht, .wetenschap, .burgerlijkeStand, .burgerlijkeStand, .basisregistratiePersonen, .basisregistratiePersonen]
    let met (n : Nat) := art1_29a_samenstelling (kern ++ List.replicate n .anders)
    met 0 = false ∧ met 2 = false ∧ met 3 = true ∧ met 9 = true ∧ met 10 = false ∧
      (List.range 6).all (fun i => !art1_29a_samenstelling (kern.eraseIdx i ++ List.replicate 6 .anders)) = true := by decide

/-- Een besluit over de bezetting van de Commissie. -/
@[artikel "1:29a" 3]
inductive Commissiebesluit where
  | benoeming
  | ontslag
  | aanwijzingVoorzitter
  | aanwijzingSecretaris
  deriving DecidableEq, Repr

/-- Art. 1:29a lid 3: de minister van Justitie benoemt en ontslaat de leden "in overeenstemming met Onze Minister van Binnenlandse Zaken". "Voorts wijst hij een voorzitter en een secretaris aan"; daarvoor
noemt de tekst die overeenstemming niet. -/
@[artikel "1:29a" 3]
def Commissiebesluit.bevoegd (b : Commissiebesluit) (doorJustitie metBinnenlandseZaken : Bool) : Bool :=
  doorJustitie && (metBinnenlandseZaken || b == .aanwijzingVoorzitter || b == .aanwijzingSecretaris)

/-- **Een lid benoemen of ontslaan kan de minister van Justitie niet alleen, de voorzitter aanwijzen wel.** Een andere minister kan niets van dit alles. -/
theorem art1_29a_lid3_samen (b : Commissiebesluit) (m : Bool) :
    (b.bevoegd true false = false ↔ b = .benoeming ∨ b = .ontslag) ∧ b.bevoegd true true = true ∧ b.bevoegd false m = false := by cases b <;> cases m <;> decide

/-- Wie de Commissie om advies vraagt. -/
@[artikel "1:29b" 1]
inductive Adviesvrager where
  | ambtenaarBurgerlijkeStand
  | anderBestuursorgaan
  /-- Bijvoorbeeld een burger of een rechter. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:29b lid 1: adviseert de Commissie? Op verzoek van een ambtenaar van de burgerlijke stand "of een ander bestuursorgaan", over "de rechtstoepassing in zaken van burgerlijke staat of
nationaliteit". -/
@[artikel "1:29b" 1]
def art1_29b_lid1_adviseert (v : Adviesvrager) (overRechtstoepassing overBurgerlijkeStaatOfNationaliteit : Bool) : Bool :=
  v != .ander && overRechtstoepassing && overBurgerlijkeStaatOfNationaliteit

/-- Art. 1:29b lid 2: een advies "van algemeen belang" wordt openbaar gemaakt, op de `wijze` die de Commissie bepaalt. `none`: het lid eist geen openbaarmaking. -/
@[artikel "1:29b" 2]
def art1_29b_lid2_openbaar (algemeenBelang : Bool) (wijze : String) : Option String := if algemeenBelang then some wijze else none

/-- **Een burger kan de Commissie niet om advies vragen, maar leest de adviezen van algemeen belang wel.** De Commissie kiest hoe zij die openbaar maakt, niet of. -/
theorem art1_29b_burger (v : Adviesvrager) (w : String) (a b : Bool) :
    (art1_29b_lid1_adviseert v true true = true ↔ v ≠ .ander) ∧ art1_29b_lid1_adviseert v a false = false ∧ art1_29b_lid1_adviseert v false b = false ∧
      art1_29b_lid2_openbaar true w = some w ∧ art1_29b_lid2_openbaar false w = none := by cases v <;> cases a <;> cases b <;> simp [art1_29b_lid1_adviseert, art1_29b_lid2_openbaar]

/-- Art. 1:29c en 1:29d: hoe een ambtenaar van de burgerlijke stand met het advies omgaat. -/
@[artikel "1:29c", artikel "1:29d"]
structure Commissieadvies where
  /-- Hij heeft gerede twijfel of een gegeven uit een buitenlandse akte of een ander buitenlands geschrift in een akte mag. -/
  geredeTwijfelBuitenlandsGegeven : Bool
  adviesGevraagd : Bool
  /-- Heeft hij het gegeven advies opgevolgd? `none`: er is nog geen advies. -/
  opgevolgd : Option Bool
  gemeldAanCommissie : Bool := false
  gemeldAanOfficier : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:29c: bij gerede twijfel is hij "gehouden het advies van de Commissie in te winnen". Art. 1:29d: volgt hij "een door de Commissie gegeven advies" niet op, dan stelt hij "de Commissie en de
officier van justitie" daarvan in kennis. Bindend is het advies niet. -/
@[artikel "1:29c", artikel "1:29d"]
def Commissieadvies.nageleefd (a : Commissieadvies) : Bool :=
  (!a.geredeTwijfelBuitenlandsGegeven || a.adviesGevraagd) && (a.opgevolgd != some false || (a.gemeldAanCommissie && a.gemeldAanOfficier))

/-- **Afwijken van een gegeven advies mag, maar niet stilletjes**: hij meldt het aan de Commissie én aan de officier van justitie. -/
theorem commissieadvies_afwijken (a : Commissieadvies) (hv : a.adviesGevraagd = true) (hg : a.opgevolgd = some false) :
    a.nageleefd = (a.gemeldAanCommissie && a.gemeldAanOfficier) := by simp [Commissieadvies.nageleefd, hv, hg]

/-- **Wie op het advies wacht, heeft nog niets geschonden**; wie bij twijfel geen advies vraagt, wel. -/
theorem commissieadvies_wachten (a : Commissieadvies) (h : a.opgevolgd = none) :
    { a with adviesGevraagd := true }.nageleefd = true ∧ { a with geredeTwijfelBuitenlandsGegeven := true, adviesGevraagd := false }.nageleefd = false := by
  simp [Commissieadvies.nageleefd, h]

/-- Waarover regels over de Commissie kunnen gaan. -/
@[artikel "1:29e", artikel "1:29a" 1]
inductive Commissieonderwerp where
  | taak
  | werkwijze
  /-- Het aantal leden en hun kringen; dat regelt art. 1:29a zelf. -/
  | samenstelling
  deriving DecidableEq, Repr

/-- Art. 1:29e: de minister van Justitie "kan nadere regels stellen omtrent de taak en de werkwijze van de Commissie". `none`: art. 1:29e geeft die bevoegdheid niet. -/
@[artikel "1:29e"]
def Commissieonderwerp.nadereRegels : Commissieonderwerp → Option Delegatiewijze
  | .taak | .werkwijze => some .kan
  | .samenstelling => none

/-- **De minister hoeft geen nadere regels te stellen, en over het aantal leden kan hij het op grond van art. 1:29e niet.** -/
theorem art1_29e_alleenTaakEnWerkwijze (o : Commissieonderwerp) : o.nadereRegels ≠ some .wordtGeregeld ∧ (o.nadereRegels = none ↔ o = .samenstelling) := by cases o <;> decide

/-- Art. 1:29f: "Telkens binnen een termijn van vier jaren" een rapport aan de minister over haar eigen werk: de uiterste dag voor het volgende. -/
@[artikel "1:29f"]
def art1_29f_uiterlijk (vorige : Dag) : Dag := Kalender.jarenLater vorige 4

/-- **Een rapport dat eerder komt, vervroegt ook het volgende**: na een rapport van 1 maart 2024 moet er een voor of op 1 maart 2028 zijn, maar na een rapport van 1 juni 2026 is dat 1 juni 2030. -/
theorem art1_29f_telkens :
    art1_29f_uiterlijk (Datum.nr ⟨2024, 3, 1⟩) = Datum.nr ⟨2028, 3, 1⟩ ∧ art1_29f_uiterlijk (Datum.nr ⟨2026, 6, 1⟩) = Datum.nr ⟨2030, 6, 1⟩ := by decide +kernel

end Wetgeving.BurgerlijkWetboek
