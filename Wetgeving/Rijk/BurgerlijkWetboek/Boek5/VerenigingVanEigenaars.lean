import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Appartementsrechten

/-!
# Burgerlijk Wetboek Boek 5, titel 9, afdeling 2 en 3: de vereniging van eigenaars en de verzekering (art. 5:124–5:138)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Een vereniging van eigenaars is een eigen soort rechtspersoon: titel 1 van Boek 2 geldt met uitzonderingen, titel 2 (de vereniging) alleen waar deze afdeling ernaar verwijst. Art. 5:137 komt in de geldende tekst niet voor.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Welke regels van Boek 2 gelden (art. 5:124, 5:125 lid 3, 5:129, 5:135) -/

/-- Een bepaling van titel 1 of 2 van Boek 2, tot op de zin nauwkeurig waar art. 5:124 dat is. -/
@[artikel "5:124" 2, artikel "5:124" 3]
structure Boek2bepaling where
  artikel : Nat
  /-- Een letter, zoals bij art. 2:19a. -/
  letter : String := ""
  lid : Nat := 1
  zin : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 5:124 lid 2: de uitgezonderde bepalingen van titel 1. -/
@[artikel "5:124" 2]
def Boek2bepaling.uitgezonderd (b : Boek2bepaling) : Bool := b.letter == "" &&
  ([4, 6, 17, 18, 20, 21, 22].contains b.artikel || (b.artikel == 13 && b.lid == 2) ||
    (b.artikel == 19 && (b.lid ≤ 3 || b.lid == 7 || ((b.lid == 4 || b.lid == 6) && b.zin == 2))))

/-- Art. 5:125 lid 3, 5:135 en 5:139 lid 2: de bepalingen van titel 2 waar titel 9 naar verwijst: art. 2:40 lid 2, 2:45 lid 4 en 2:48, en voor wijziging van de akte delen van art. 2:42. -/
@[artikel "5:124" 3, artikel "5:125" 3, artikel "5:135"]
def Boek2bepaling.titel2Toegepast (b : Boek2bepaling) : Bool := b.letter == "" &&
  ((b.artikel == 40 && b.lid == 2) || (b.artikel == 45 && b.lid == 4) || b.artikel == 48 || (b.artikel == 42 && ((b.lid ≤ 2 && b.zin == 1) || b.lid == 3)))

/-- Art. 5:124 lid 2 en 3: geldt de bepaling voor de vereniging van eigenaars? Titel 1 loopt tot en met art. 2:25, titel 2 tot en met art. 2:52. -/
@[artikel "5:124" 1, artikel "5:124" 2, artikel "5:124" 3]
def Boek2bepaling.geldtVoorVve (b : Boek2bepaling) : Bool := if b.artikel ≤ 25 then !b.uitgezonderd else b.artikel ≤ 52 && b.titel2Toegepast

/-- **De redelijkheid en billijkheid van art. 2:8 geldt tussen buren in een flat, de rechten van een gewone vereniging niet.** Een tiende van de leden kan bijvoorbeeld geen vergadering afdwingen (art. 2:41 lid 2), en doeloverschrijding is wel een
grond voor vernietiging (art. 2:7). -/
theorem art5_124_buren : Boek2bepaling.geldtVoorVve { artikel := 8 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 41, lid := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 7 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 48 } = true := by decide

/-- **Van titel 2 gelden alleen losse leden**: besluiten buiten vergadering (2:40 lid 2), vertegenwoordiging door anderen (2:45 lid 4), de jaarstukken (2:48) en delen van 2:42. De buren van die leden gelden niet. -/
theorem art5_124_losseLeden : (Boek2bepaling.geldtVoorVve { artikel := 40, lid := 2 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 40, lid := 1 } = false) ∧ (Boek2bepaling.geldtVoorVve { artikel := 45, lid := 4 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 45, lid := 3 } = false) ∧
    (Boek2bepaling.geldtVoorVve { artikel := 42, lid := 2 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 2, zin := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 3 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 4 } = false) ∧
    (Boek2bepaling.geldtVoorVve { artikel := 19, lid := 4 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 4, zin := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 6 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 6, zin := 2 } = false ∧
      Boek2bepaling.geldtVoorVve { artikel := 19, lid := 7 } = false) := by decide

/-- De tien uitgezonderde artikelen en leden van titel 1, naast de artikelen eromheen die wel gelden. -/
theorem art5_124_uitgezonderd : ([4, 6, 17, 18, 19, 20, 21, 22].all fun a => !Boek2bepaling.geldtVoorVve { artikel := a }) = true ∧ ([1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25].all fun a => Boek2bepaling.geldtVoorVve { artikel := a }) = true := by decide

/-- **De vereniging kan niet worden verboden of omgezet, en zij wordt niet ontbonden door een besluit**: art. 2:18, 2:19 lid 1 en 2:20 gelden niet. Zij verdwijnt met de splitsing (art. 5:147). Art. 2:19a, ontbinding door de Kamer van Koophandel, wordt niet uitgezonderd, hoewel
de grond waarop het rust (art. 2:19 lid 1 onder e) dat wel is. -/
theorem art5_124_nietOntbinden : Boek2bepaling.geldtVoorVve { artikel := 20 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 18 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 5 } = true ∧
    Boek2bepaling.geldtVoorVve { artikel := 19, letter := "a" } = true := by decide

/-- **Een onbekwame eigenaar kan in de vergadering niet zelf stemmen**, ook niet als de statuten zwijgen: art. 2:13 lid 2, dat dit bij een vereniging toelaat, geldt niet. -/
theorem art5_124_onbekwaam : Boek2bepaling.geldtVoorVve { artikel := 13, lid := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 13, lid := 1 } = true ∧ art2_13_stemtZelf true true false = true := by decide

/-- Waarmee een besluit in strijd kan zijn (art. 5:129). -/
@[artikel "5:129" 1, artikel "5:129" 2]
inductive Besluitnorm where
  | wet
  /-- De akte van splitsing, met daarin het reglement van art. 5:111 onder d. -/
  | splitsingsakte
  /-- Een ander reglement, zoals gebruiksregels van de vergadering (art. 5:128). -/
  | anderReglement
  deriving DecidableEq, Repr

/-- Art. 5:129: voor art. 2:14 telt de splitsingsakte als statuten, en het reglement in die akte telt voor art. 2:15 lid 1 onder c niet als reglement. -/
@[artikel "5:129" 1, artikel "5:129" 2]
def Besluitnorm.gebrek : Besluitnorm → Besluitgebreken
  | .wet | .splitsingsakte => { materieleStrijdMetWetOfStatuten := true }
  | .anderReglement => { strijdMetReglement := true }

/-- **Een besluit in strijd met het splitsingsreglement is nietig, een besluit in strijd met de huisregels maar vernietigbaar.** Wie een maand wacht, kan tegen het tweede niets meer doen, tegen het eerste wel. -/
theorem art5_129_huisregels : Besluitnorm.splitsingsakte.gebrek.geldigheid = .nietig ∧ Besluitnorm.anderReglement.gebrek.geldigheid = .vernietigbaar := by decide

/-! ## Leden, vergadering en stemmen (art. 5:125, 5:127, 5:127a en 5:128) -/

/-- Art. 5:125 lid 2: lidmaatschap van rechtswege: lid is precies wie appartementseigenaar is. -/
@[artikel "5:125" 2]
def art5_125_lid (appartementen : List Appartementsrecht) (persoon : String) : Bool := appartementen.any (·.eigenaar == persoon)

/-- Art. 5:125 lid 1: de vergadering heeft alle bevoegdheden die niet door wet of statuten aan een ander orgaan zijn gegeven, net als art. 2:40 lid 1. Lid 3: met art. 2:40 lid 2 kan ook buiten vergadering worden besloten, als allen instemmen en het bestuur het vooraf weet. Eerst de bevoegdheid, dan het besluit buiten vergadering. -/
@[artikel "5:125" 1, artikel "5:125" 3]
def art5_125_vergadering (opgedragenAanAnder allenStemmenIn voorkennisBestuur : Bool) : Bool × Bool := art2_40_bevoegdheidEnBesluit opgedragenAanAnder allenStemmenIn voorkennisBestuur

/-- **Wie zijn flat verkoopt is meteen geen lid meer, en opzeggen kan niet.** Per app besluiten kan alleen als iedereen het eens is en het bestuur ervan wist. -/
theorem art5_125_verkocht (a : Appartementsrecht) (koper : String) (h : koper ≠ a.eigenaar) : art5_125_lid [a] a.eigenaar = true ∧ art5_125_lid [{ a with eigenaar := koper }] a.eigenaar = false ∧ art5_125_vergadering false true false = (true, false) ∧ art5_125_vergadering false true true = (true, true) := by
  refine ⟨by simp [art5_125_lid], by simp [art5_125_lid, h], rfl, rfl⟩

/-- Een stemming in de vergadering (art. 5:127 lid 1). -/
@[artikel "5:127" 1]
structure VveStemming where
  voor : Nat
  tegen : Nat
  /-- De stemmen die aan alle appartementseigenaars samen toekomen. -/
  totaal : Nat
  /-- De uitkomst volgens een afwijkende meerderheid in de statuten. -/
  volgensStatuten : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 1: een volstrekte meerderheid van de uitgebrachte stemmen, tenzij de statuten anders bepalen. -/
@[artikel "5:127" 1]
def VveStemming.aangenomen (s : VveStemming) : Bool := s.volgensStatuten.getD (decide (s.voor + s.tegen < 2 * s.voor))

/-- Vier vijfde van alle stemmen, niet van de uitgebrachte (art. 5:126 lid 3 en 5:139 lid 2). `statutair`: een grotere meerderheid uit de akte, als breuk. -/
@[artikel "5:126" 3, artikel "5:139" 2]
def VveStemming.vierVijfde (s : VveStemming) (groter : Option (Nat × Nat) := none) : Bool := decide (4 * s.totaal ≤ 5 * s.voor) && groter.all fun (t, n) => decide (t * s.totaal ≤ n * s.voor)

/-- **Staken de stemmen, dan is het voorstel verworpen, en wie thuisblijft telt alleen bij vier vijfde mee als tegenstem.** Met 7 van de 10 stemmen en niemand tegen is een gewoon besluit aangenomen, een aktewijziging niet. -/
theorem art5_127_thuisblijven : VveStemming.aangenomen ⟨5, 5, 10, none⟩ = false ∧ VveStemming.aangenomen ⟨7, 0, 10, none⟩ = true ∧ VveStemming.vierVijfde ⟨7, 0, 10, none⟩ = false ∧ VveStemming.vierVijfde ⟨8, 2, 10, none⟩ = true ∧
    VveStemming.vierVijfde ⟨8, 2, 10, none⟩ (some (9, 10)) = false := by decide

/-- Wie in de vergadering komt (art. 5:127 en 5:127a). -/
@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
inductive Vergaderdeelnemer where
  | appartementseigenaar
  | voorzitter
  | bestuur
  /-- Lid 3: de eigenaar van een door ondersplitsing ontstaan appartement. -/
  | ondereigenaar
  /-- Lid 3: het bestuur van de onderveniging. -/
  | bestuurOndervereniging
  /-- Art. 5:127a: de gemeente, met deze machtiging van de kantonrechter. -/
  | gemeente (gemachtigd : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
inductive Vergaderrecht where
  | bijeenroepen | bijwonen | woordVoeren | stemmen
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 1–3 en 5:127a lid 1: wie mag wat? Ondereigenaars mogen erbij zijn, maar hun stemmen brengt het bestuur van de ondervereniging uit. Een gemachtigde gemeente kan bijeenroepen, bijwonen en spreken, niet stemmen. -/
@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
def Vergaderdeelnemer.mag (d : Vergaderdeelnemer) (r : Vergaderrecht) : Bool := match d with
  | .appartementseigenaar => r != .bijeenroepen
  | .voorzitter | .bestuur => r == .bijeenroepen
  | .ondereigenaar => r == .bijwonen
  | .bestuurOndervereniging => r != .bijeenroepen
  | .gemeente m => m && r != .stemmen
  | .buitenstaander => false

/-- Art. 5:127 lid 3: de stemmen van een ondergesplitst appartement hoeven niet eensluidend te zijn: het bestuur brengt ze uit zoals ze zijn verdeeld. Samen zijn het er nooit meer dan het oude aantal. -/
@[artikel "5:127" 3]
def ondersplitsingStemmen (stemmenVanOudAppartement : Nat) (onderaandelen : List Nat) : List Nat := evenredig stemmenVanOudAppartement onderaandelen

/-- **Een onderbuurman uit een ondersplitsing zit erbij en zwijgt**: het bestuur van zijn ondervereniging spreekt en stemt. De gemeente mag na machtiging alles behalve stemmen. -/
theorem art5_127_ondersplitsing (s : Nat) (o : List Nat) : Vergaderdeelnemer.ondereigenaar.mag .bijwonen = true ∧ Vergaderdeelnemer.ondereigenaar.mag .stemmen = false ∧ Vergaderdeelnemer.bestuurOndervereniging.mag .stemmen = true ∧
    (Vergaderdeelnemer.gemeente true).mag .woordVoeren = true ∧ (Vergaderdeelnemer.gemeente true).mag .stemmen = false ∧ (Vergaderdeelnemer.gemeente false).mag .bijwonen = false ∧ (ondersplitsingStemmen s o).sum ≤ s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, evenredig_nietMeer s o⟩

/-- Art. 5:127 lid 2: de vergadering kiest de voorzitter uit de leden, tenzij de statuten anders bepalen. -/
@[artikel "5:127" 2]
def art5_127_voorzitterKan (isLid : Bool) (statuten : Option Bool) : Bool := statuten.getD isLid

/-- Waarover de gemeente voorstellen mag doen (art. 5:127a lid 1 onder b). -/
@[artikel "5:127a" 1]
inductive Gemeentevoorstel where
  | beheerEnOnderhoud | bijdragenReservefonds | anderLidmaatschap | samenstellingBestuur | uitbestedenBeheer
  /-- Iets anders, zoals een huisdierenverbod. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 5:127a lid 1: kan de kantonrechter de gemeente machtigen? Alleen als een gemeenschappelijk gedeelte ernstig dreigt niet aan de regels voor bestaande bouw (art. 4.3 Omgevingswet) te voldoen, en alleen voor deze voorstellen. -/
@[artikel "5:127a" 1]
def Gemeentevoorstel.kan (v : Gemeentevoorstel) (ernstigeDreiging gemeenschappelijkGedeelte gemachtigd : Bool) : Bool := ernstigeDreiging && gemeenschappelijkGedeelte && gemachtigd && v != .anders

vereist Omgevingswet art "4.3" lid 1 voor Gemeentevoorstel.kan omdat "art. 5:127a lid 1: de regels voor het in stand houden van bouwwerken"

/-- Art. 5:127a lid 2 en 3: is de oproeping door de gemeente geldig? Zij vermeldt de machtiging en dat de gemeente betaalt, en volgt de wijze uit reglement of statuten. Dat de machtiging ten onrechte was gegeven, maakt niet uit; beroep is er niet, alleen cassatie in het belang der wet. -/
@[artikel "5:127a" 2, artikel "5:127a" 3]
def art5_127a_oproepingGeldig (gemachtigd vermeldtMachtigingEnKosten opDeVoorgeschrevenWijze _tenOnrechteVerleend : Bool) : Bool := gemachtigd && vermeldtMachtigingEnKosten && opDeVoorgeschrevenWijze

/-- **Een slapende vereniging kan door de gemeente worden wakker gemaakt, maar pas als het gebouw gevaar loopt**, en alleen om over onderhoud te praten. Zit het gevaar in één woning, dan helpt dit artikel niet. -/
theorem art5_127a_slapend (o : Bool) : Gemeentevoorstel.beheerEnOnderhoud.kan true true true = true ∧ Gemeentevoorstel.beheerEnOnderhoud.kan true false true = false ∧ Gemeentevoorstel.anders.kan true true true = false ∧ art5_127a_oproepingGeldig true true true o = true ∧
    art5_127_voorzitterKan false none = false ∧ art5_127_voorzitterKan false (some true) = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:128: de vergadering kan regels geven over het gebruik van de gemeenschappelijke gedeelten, voor zover het reglement er niets over zegt. Tegenover een gebruiker gelden zij na zijn instemming of een beslissing van de kantonrechter. -/
@[artikel "5:128" 1, artikel "5:128" 2]
def art5_128_regelGeldt (gemeenschappelijkGedeelte reglementRegeltHet : Bool) (gebruiker : Option Gebruikersregel) : Bool := gemeenschappelijkGedeelte && !reglementRegeltHet && gebruiker.all fun g => { g with instemmingNodig := true }.geldt

/-- **"Geen fietsen in de hal" bindt de eigenaar meteen en zijn huurder pas als die ja zegt**, ook als de huurder na de regel kwam wonen. Bij een reglementsbepaling is dat anders (art. 5:120 lid 3). -/
theorem art5_128_fietsen : let huurder : Gebruikersregel := { overGebruikBeheerOnderhoud := true }
    art5_128_regelGeldt true false none = true ∧ art5_128_regelGeldt true false (some huurder) = false ∧ huurder.geldt = true ∧ art5_128_regelGeldt true false (some { huurder with ingestemd := .gegeven }) = true ∧
    art5_128_regelGeldt true true none = false ∧ art5_128_regelGeldt false false none = false := by decide

/-! ## Beheer en reservefonds (art. 5:126) -/

/-- Hoe de jaarlijkse reservering is bepaald (art. 5:126 lid 2). -/
@[artikel "5:126" 2]
inductive Reservering where
  /-- Onder a: volgens een onderhoudsplan voor de gemeenschappelijke gedeelten, met werk, kosten en een gelijkmatige toerekening. `bedrag`: door de vergadering ter uitvoering ervan vastgesteld. -/
  | onderhoudsplan (vastgesteld : Dag) (looptijdJaren : Nat) (volledigMetKosten : Bool) (bedrag : Nat)
  /-- Onder b: een deel van de herbouwwaarde. -/
  | herbouwwaarde (waarde : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 2: is een storting op dag `op` genoeg? Het plan is hoogstens vijf jaar oud en beslaat ten minste tien jaar. Onder b: een half procent van de herbouwwaarde. De plicht geldt alleen voor een gebouw dat (deels) voor bewoning is bestemd. -/
@[artikel "5:126" 2]
def Reservering.genoeg (r : Reservering) (storting : Nat) (op : Dag) (voorBewoning : Bool := true) : Bool := !voorBewoning || match r with
  | .onderhoudsplan vastgesteld looptijd volledig bedrag => decide (op ≤ jarenLater vastgesteld 5) && decide (10 ≤ looptijd) && volledig && decide (bedrag ≤ storting)
  | .herbouwwaarde waarde => decide (waarde ≤ 200 * storting)

/-- **Een flat met een herbouwwaarde van twee miljoen moet € 10.000 per jaar opzijzetten, tenzij een vers onderhoudsplan minder zegt.** Een plan van zes jaar oud telt niet meer. Voor een bedrijfsgebouw geldt geen minimum. -/
theorem art5_126_tweeMiljoen (op : Dag) : (Reservering.herbouwwaarde 200000000).genoeg 1000000 op = true ∧ (Reservering.herbouwwaarde 200000000).genoeg 999999 op = false ∧ (Reservering.herbouwwaarde 200000000).genoeg 0 op false = true ∧
    (Reservering.onderhoudsplan (Datum.nr ⟨2021, 3, 1⟩) 10 true 400000).genoeg 400000 (Datum.nr ⟨2026, 3, 1⟩) = true ∧ (Reservering.onderhoudsplan (Datum.nr ⟨2021, 3, 1⟩) 10 true 400000).genoeg 400000 (Datum.nr ⟨2026, 3, 2⟩) = false := by
  refine ⟨by simp [Reservering.genoeg], by simp [Reservering.genoeg], rfl, by decide +kernel, by decide +kernel⟩

/-- Waar het reservefonds staat (art. 5:126 lid 3). -/
@[artikel "5:126" 3]
structure Reserverekening where
  /-- Een afzonderlijke betaal- of spaarrekening op naam van de vereniging. -/
  afzonderlijkOpNaam : Bool
  /-- Afwijking bij reglement. -/
  reglementWijktAf : Bool := false
  /-- Afwijking bij besluit van de vergadering. -/
  besluit : Option VveStemming := none
  /-- Een bankgarantie op naam van de vereniging. -/
  bankgarantie : Bool := false
  deriving DecidableEq, Repr

@[artikel "5:126" 3]
def Reserverekening.voldoet (r : Reserverekening) : Bool := r.afzonderlijkOpNaam || r.reglementWijktAf || r.besluit.any (·.vierVijfde) || r.bankgarantie

vereist WetOpHetFinancieelToezicht art "1:1" voor Reserverekening omdat "art. 5:126 lid 3: betaalrekening en spaarrekening"

/-- **Het spaargeld op de rekening van de penningmeester zetten kan alleen als vier vijfde van alle stemmen daarvoor is.** -/
theorem art5_126_penningmeester : Reserverekening.voldoet { afzonderlijkOpNaam := false } = false ∧ Reserverekening.voldoet { afzonderlijkOpNaam := false, besluit := some ⟨7, 0, 10, none⟩ } = false ∧ Reserverekening.voldoet { afzonderlijkOpNaam := false, besluit := some ⟨8, 0, 10, none⟩ } = true ∧
    Reserverekening.voldoet { afzonderlijkOpNaam := false, bankgarantie := true } = true := by decide

/-- **Elke uitweg van art. 5:126 lid 3 is op zichzelf genoeg**: een eigen rekening, het reglement of een bankgarantie. -/
theorem art5_126_uitwegen (r g : Bool) (b : Option VveStemming) : Reserverekening.voldoet ⟨true, r, b, g⟩ = true ∧ Reserverekening.voldoet ⟨false, true, b, g⟩ = true ∧ Reserverekening.voldoet ⟨false, r, b, true⟩ = true := by
  simp [Reserverekening.voldoet]

/-- Wat de vereniging doet (art. 5:126 lid 1 en 4–7). -/
@[artikel "5:126" 1, artikel "5:126" 4, artikel "5:126" 5, artikel "5:126" 6, artikel "5:126" 7]
inductive VveHandeling where
  /-- Lid 1: beheer; `privegedeelte`: van een gedeelte dat als afzonderlijk geheel wordt gebruikt. -/
  | beheer (privegedeelte : Bool)
  /-- Lid 4: een geldlening; `reglementVerbiedt`: uitdrukkelijk. -/
  | geldlening (reglementVerbiedt : Bool)
  /-- Lid 5: de eigenaars in en buiten rechte vertegenwoordigen. -/
  | vertegenwoordigen (binnenBevoegdheid : Bool)
  /-- Lid 6: optreden tegen een eigenaar of iemand die van hem een gebruiksrecht heeft, wegens plichten tegenover elkaar uit wet of reglement. -/
  | nalevingAfdwingen (plichtUitWetOfReglement : Bool)
  /-- Lid 7: een onderhoudscontract; `overgedragen`: van de `totaal` stemmen zijn er zoveel overgedragen sinds de oprichting. -/
  | onderhoudscontract (jaren overgedragen totaal : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 1 en 4–7: is de vereniging bevoegd? Een contract van meer dan een jaar mag pas als twee derde van de appartementen is overgedragen. -/
@[artikel "5:126" 1, artikel "5:126" 4, artikel "5:126" 5, artikel "5:126" 6, artikel "5:126" 7]
def VveHandeling.bevoegd : VveHandeling → Bool
  | .beheer prive => !prive
  | .geldlening verbiedt => !verbiedt
  | .vertegenwoordigen b | .nalevingAfdwingen b => b
  | .onderhoudscontract jaren overgedragen totaal => decide (jaren ≤ 1) || decide (2 * totaal ≤ 3 * overgedragen)

/-- **Een projectontwikkelaar kan de eerste bewoners niet opzadelen met zijn eigen onderhoudsbedrijf voor tien jaar.** Zolang er minder dan twee van de drie appartementen zijn verkocht, mag een contract hoogstens een jaar duren. -/
theorem art5_126_ontwikkelaar : (VveHandeling.onderhoudscontract 10 19 30).bevoegd = false ∧ (VveHandeling.onderhoudscontract 10 20 30).bevoegd = true ∧ (VveHandeling.onderhoudscontract 1 0 30).bevoegd = true ∧ (VveHandeling.beheer true).bevoegd = false ∧ (VveHandeling.geldlening false).bevoegd = true := by decide

/-! ## Vernietiging van een besluit (art. 5:130) -/

/-- Een verzoek om een besluit te vernietigen (art. 5:130). -/
@[artikel "5:130" 1, artikel "5:130" 2]
structure VveVernietigingsverzoek where
  gebreken : Besluitgebreken
  /-- Iemand die volgens art. 2:15 lid 3 vernietiging kan vorderen. -/
  bevoegdeVerzoeker : Bool := true
  /-- De eerste dag waarop hij van het besluit kennisnam of kon kennisnemen. -/
  kennisVanaf : Dag
  verzoekOp : Dag

/-- Art. 5:130 lid 1 en 2: kan de kantonrechter vernietigen? Het verzoek moet binnen een maand na de dag van (mogelijke) kennisneming. -/
@[artikel "5:130" 1, artikel "5:130" 2]
def VveVernietigingsverzoek.toewijsbaar (v : VveVernietigingsverzoek) : Bool :=
  v.gebreken.geldigheid == .vernietigbaar && v.bevoegdeVerzoeker && (AlgemeneTermijnenwet.einddag v.kennisVanaf (.maanden 1)).any (v.verzoekOp ≤ ·)

/-- **In een flat heeft men een maand om een besluit aan te vechten, in een gewone vereniging een jaar** (art. 2:15 lid 5). Wie de notulen op 2 maart kreeg, is op 3 april te laat. Ook wie ze niet las: "heeft kunnen kennis nemen" is genoeg. -/
theorem art5_130_maand : let d := Datum.nr ⟨2026, 3, 2⟩; let g : Besluitgebreken := { totstandkomingsgebrek := true }
    VveVernietigingsverzoek.toewijsbaar { gebreken := g, kennisVanaf := d, verzoekOp := Datum.nr ⟨2026, 4, 2⟩ } = true ∧ VveVernietigingsverzoek.toewijsbaar { gebreken := g, kennisVanaf := d, verzoekOp := Datum.nr ⟨2026, 4, 3⟩ } = false ∧
    ((VernietigingsvorderingBesluit.belanghebbende true true).uitslag g true (some d) none none (Datum.nr ⟨2027, 3, 2⟩)).1 = true := by decide +kernel

/-- Art. 5:130 lid 3 en 5:138: de laatste dag voor hoger beroep: een maand na de dagtekening van de eindbeschikking. -/
@[artikel "5:130" 3, artikel "5:138"]
def vveHogerBeroepTot (eindbeschikking : Dag) : Option Dag := AlgemeneTermijnenwet.einddag eindbeschikking (.maanden 1)

/-- Art. 5:130 lid 3 en 4: alle stemgerechtigden en de vereniging worden bij name opgeroepen, en de rechter kan het besluit schorsen zolang niet onherroepelijk is beslist. Eerst of de oproeping volledig is, dan of schorsing kan. -/
@[artikel "5:130" 3, artikel "5:130" 4]
def art5_130_procedure (stemgerechtigden opgeroepen : List String) (verenigingOpgeroepen onherroepelijkBeslist : Bool) : Bool × Bool := (verenigingOpgeroepen && stemgerechtigden.all opgeroepen.contains, !onherroepelijkBeslist)

/-- Alleen de vereniging oproepen is niet genoeg: elke stemgerechtigde moet bij name. Hoger beroep tegen een beschikking van 2 maart 2026 kan tot en met 2 april. -/
theorem art5_130_oproepen : art5_130_procedure ["A", "B"] ["A"] true false = (false, true) ∧ art5_130_procedure ["A", "B"] ["A", "B"] true true = (true, false) ∧ vveHogerBeroepTot (Datum.nr ⟨2026, 3, 2⟩) = some (Datum.nr ⟨2026, 4, 2⟩) := by decide +kernel

/-! ## Het bestuur (art. 5:131–5:134) -/

/-- Art. 5:131 lid 1 en 5:135 met 2:45 lid 4: wie de vereniging tegenover derden vertegenwoordigt. -/
@[artikel "5:131" 1, artikel "5:135"]
inductive Vertegenwoordiger where
  /-- Een bestuurder; `statutenAnders`: bij meer bestuurders wijken de statuten af van de regel dat ieder alleen bevoegd is. -/
  | bestuurder (meerBestuurders statutenAnders : Bool)
  /-- Iemand anders, aangewezen in de statuten (art. 2:45 lid 4). -/
  | statutairAangewezen
  | anderLid
  deriving DecidableEq, Repr

/-- Art. 5:131 lid 1 en 5:135: kan deze persoon de vereniging alleen binden? -/
@[artikel "5:131" 1, artikel "5:135"]
def Vertegenwoordiger.alleenBevoegd : Vertegenwoordiger → Bool
  | .bestuurder meer anders => !(meer && anders)
  | .statutairAangewezen => true
  | .anderLid => false

/-- Art. 5:131 lid 1: het aantal bestuurders: één, tenzij de statuten er meer noemen. -/
@[artikel "5:131" 1]
def art5_131_aantal (statuten : Option Nat) : Nat := max 1 (statuten.getD 1)

/-- **Een vereniging van eigenaars heeft standaard één bestuurder, en die mag alles alleen tekenen.** -/
theorem art5_131_eenBestuurder (a : Bool) : art5_131_aantal none = 1 ∧ (Vertegenwoordiger.bestuurder false a).alleenBevoegd = true ∧ (Vertegenwoordiger.bestuurder true true).alleenBevoegd = false ∧ Vertegenwoordiger.anderLid.alleenBevoegd = false := by cases a <;> decide

/-- Art. 5:131 lid 2: de vergadering benoemt, schorst en ontslaat de bestuurder, lid of niet. De rechter kan geen herstel van zijn dienstbetrekking uitspreken; een vergoeding kan wel. Eerst of ontslag nu kan, dan of herstel kan worden bevolen. -/
@[artikel "5:131" 2]
def art5_131_ontslag (besluitVergadering : VveStemming) (_dienstbetrekking : Bool) : Bool × Bool := (besluitVergadering.aangenomen, false)

/-- Art. 5:131 lid 3 en 4: een aanwijzing of beperking van de vergadering aan het bestuur werkt alleen tegen een wederpartij die haar kende of behoorde te kennen. Wie goede reden tot twijfel had, geldt als iemand die haar behoorde te kennen (art. 3:11). -/
@[artikel "5:131" 3, artikel "5:131" 4]
def art5_131_tegenWederpartij (beperktBijBesluit : Bool) (w : Wetenschap) : Bool := beperktBijBesluit && !w.teGoederTrouw

/-- **Een schilder die goede reden had om aan de toestemming te twijfelen en niets navroeg, kan zich niet op zijn onwetendheid beroepen**, ook niet als navraag onmogelijk was. Mocht hij na navraag gerust zijn, dan houdt hij zijn contract. -/
theorem art5_131_lid4_twijfel (w : Wetenschap) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art5_131_tegenWederpartij true w = true ∧
    art5_131_tegenWederpartij true { redenTotTwijfel := true, twijfelWeggenomen := true } = false := by
  refine ⟨?_, rfl⟩
  rcases hn with hn | hn <;> simp [art5_131_tegenWederpartij, Wetenschap.teGoederTrouw, h, hn]

/-- **De vergadering kan het bestuur verbieden een dure schilder te nemen, maar de schilder die daar niets van weet, houdt zijn contract.** Ontslaan kan met een gewone meerderheid, op elk moment. -/
theorem art5_131_schilder (d : Bool) : art5_131_tegenWederpartij true {} = false ∧ art5_131_tegenWederpartij true { behoordeTeKennen := true } = true ∧ art5_131_tegenWederpartij false { kende := true } = false ∧ art5_131_ontslag ⟨6, 4, 10, none⟩ d = (true, false) := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 5:132: moet een eigenaar of gebruiker een bestuurder, of iemand die deze aanwijst, binnenlaten? Alleen als de taak van het bestuur dat nodig maakt. -/
@[artikel "5:132"]
def art5_132_toegang (bestuurderOfAangewezene noodzakelijkVoorTaak : Bool) : Bool := bestuurderOfAangewezene && noodzakelijkVoorTaak

/-- **De bestuurder mag binnen om een lek te zoeken, niet om te kijken of er een hond is**, en een buur mag dat nooit uit zichzelf. -/
theorem art5_132_lek : art5_132_toegang true true = true ∧ art5_132_toegang true false = false ∧ art5_132_toegang false true = false := by decide

/-- Wie het bestuur waarneemt (art. 5:133). -/
@[artikel "5:133" 1, artikel "5:133" 2]
inductive Bestuurswaarnemer where
  | overigeBestuurders | voorzitter | andereVoorziening
  deriving DecidableEq, Repr

/-- Art. 5:133: bij belet of ontstentenis van het bestuur treedt de voorzitter op, tenzij statuten of vergadering iets anders regelen (lid 1). Bij een tegenstrijdig belang van een bestuurder nemen de andere bestuurders het over, en bij hun belet of ontstentenis de voorzitter (lid 2). Leeskeuze: lid 2 kent geen
andere voorziening. -/
@[artikel "5:133" 1, artikel "5:133" 2]
def art5_133_waarnemer (tegenstrijdigBelang andereBestuurdersBeschikbaar andereVoorziening : Bool) : Bestuurswaarnemer :=
  if tegenstrijdigBelang then (if andereBestuurdersBeschikbaar then .overigeBestuurders else .voorzitter) else if andereVoorziening then .andereVoorziening else .voorzitter

/-- **Wil de enige bestuurder zijn eigen schildersbedrijf inhuren, dan tekent de voorzitter.** -/
theorem art5_133_eigenBedrijf (v : Bool) : art5_133_waarnemer true false v = .voorzitter ∧ art5_133_waarnemer true true v = .overigeBestuurders ∧ art5_133_waarnemer false false true = .andereVoorziening := ⟨rfl, rfl, rfl⟩

/-- Art. 5:134: een exploot of kennisgeving aan de gezamenlijke eigenaars kan bij een bestuurder worden gedaan, ook zonder hun namen. Hij geeft de inhoud onverwijld door. Eerst of zij geldig is, dan of de bestuurder zijn plicht deed. -/
@[artikel "5:134" 1, artikel "5:134" 2]
def art5_134_kennisgeving (aanBestuurder metAlleNamen onverwijldDoorgegeven : Bool) : Bool × Bool := (aanBestuurder || metAlleNamen, !aanBestuurder || onverwijldDoorgegeven)

/-- **Een dagvaarding bij de bestuurder geldt tegen alle eigenaars, ook als hij haar laat liggen.** -/
theorem art5_134_blijftLiggen : art5_134_kennisgeving true false false = (true, false) ∧ (art5_134_kennisgeving false false true).1 = false := by decide

/-- Zonder de namen van alle eigenaars moet het exploot naar een bestuurder; met alle namen hoeft dat niet. Een bestuurder die het doorgeeft, doet zijn plicht. -/
theorem art5_134_namen (d : Bool) : art5_134_kennisgeving false true d = (true, true) ∧ art5_134_kennisgeving true false true = (true, true) := by cases d <;> decide

/-- **De jaarstukken volgen de regels van een gewone vereniging** (art. 5:135 met 2:48): een vergadering binnen zes maanden na het boekjaar, en zonder accountant een kascommissie van twee leden die niet in het bestuur zitten. -/
theorem art5_135_kascommissie : Boek2bepaling.geldtVoorVve { artikel := 48, lid := 2 } = true ∧ art2_48_kascommissie false none 1 true true true = false ∧ art2_48_kascommissie false none 2 true true true = true ∧
    art2_48_gewoneStukken {} (Datum.nr ⟨2025, 12, 31⟩) (some (Datum.nr ⟨2026, 7, 1⟩)) none true true true = false ∧
    art2_48_gewoneStukken {} (Datum.nr ⟨2025, 12, 31⟩) (some (Datum.nr ⟨2026, 6, 30⟩)) none true true true = true ∧ Vertegenwoordiger.statutairAangewezen.alleenBevoegd = art2_45_vertegenwoordigt (.anderVolgensStatuten true) false .geen {} false false none 0 := by decide +kernel

/-! ## Verzekering en herstel (art. 5:136 en 5:138) -/

/-- Art. 5:136 lid 1: wie volgens het reglement moet verzekeren, vertegenwoordigt de eigenaars bij de verzekeraar en beheert het geld. Lid 5: het reglement kan anders bepalen. -/
@[artikel "5:136" 1, artikel "5:136" 5]
def art5_136_beheerder (moetVerzekeren : String) (reglementAnders : Option String) : String := reglementAnders.getD moetVerzekeren

/-- Een grond om verzekeringsgeld uit te keren aan de eigenaars (art. 5:136 lid 4). -/
@[artikel "5:136" 4]
inductive Uitkeringsgrond where
  /-- a: na het herstel is er over; het bedrag. -/
  | overschotNaHerstel (over : Nat)
  /-- b: de vergadering besloot op deze dag van (verder) herstel af te zien. -/
  | afgezienVanHerstel (besloten : Dag)
  /-- c -/
  | splitsingOpgeheven
  /-- Geen van deze: het geld is voor herstel (lid 2). -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 5:136 lid 2 en 4: wat op dag `op` mag worden uitgekeerd, naar de verhouding van de eigenaars. Leeskeuze: na een besluit om niet te herstellen moeten drie maanden voorbij zijn. -/
@[artikel "5:136" 2, artikel "5:136" 4]
def Uitkeringsgrond.uitkering (g : Uitkeringsgrond) (v : Appartementsverdeling) (penningen : Nat) (op : Dag) : List Nat := v.bijdragen <| match g with
  | .overschotNaHerstel over => min over penningen
  | .afgezienVanHerstel besloten => if maandenLater besloten 3 ≤ op then penningen else 0
  | .splitsingOpgeheven => penningen
  | .geen => 0

/-- **Na een brand gaat het verzekeringsgeld naar het gebouw, niet naar de bewoners.** Besluiten zij niet te herstellen, dan is er drie maanden om daar nog op terug te komen. -/
theorem art5_136_brand (op : Dag) : let v : Appartementsverdeling := ⟨["A", "B"], none⟩; let g := Uitkeringsgrond.afgezienVanHerstel (Datum.nr ⟨2026, 1, 15⟩)
    Uitkeringsgrond.geen.uitkering v 1000 op = [0, 0] ∧ g.uitkering v 1000 (Datum.nr ⟨2026, 4, 14⟩) = [0, 0] ∧ g.uitkering v 1000 (Datum.nr ⟨2026, 4, 15⟩) = [500, 500] ∧ (Uitkeringsgrond.overschotNaHerstel 200).uitkering v 1000 op = [100, 100] ∧
    art5_136_beheerder "vereniging" none = "vereniging" := by
  refine ⟨by simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig], by decide +kernel, by decide +kernel, by simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig], rfl⟩

/-- Art. 5:136 lid 2, tweede zin, met 5:119 lid 2: een eigen verbouwing telt bij het herstel alleen mee als de eigenaar haar tijdig aan de vereniging had gemeld. Lid 3: herstel van een privégedeelte volgt zoveel mogelijk zijn aanwijzingen. -/
@[artikel "5:136" 2, artikel "5:136" 3]
def art5_136_waardeVoorVerhouding (waardeZonderVerbouwing verbouwing : Nat) (tijdigGemeld : Bool) : Nat := waardeZonderVerbouwing + if tijdigGemeld then verbouwing else 0

/-- **Wie zijn dure badkamer niet meldde, krijgt na de brand een gewone terug.** -/
theorem art5_136_badkamer (w b : Nat) : art5_136_waardeVoorVerhouding w b false = w ∧ art5_136_waardeVoorVerhouding w b true = w + b := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
