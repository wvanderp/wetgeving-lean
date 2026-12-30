import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.CooperatieToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVermogen

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 4: de algemene vergadering bijeenroepen (art. 2:107–2:116)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Stemmen en statuten wijzigen staan in `Boek2/NvStemmen.lean`. Waar de wet certificaathouders gelijkstelt met aandeelhouders, gaat het om certificaten die met medewerking van de vennootschap zijn uitgegeven.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bevoegdheid en inlichtingen (art. 2:107) -/

/-- Art. 2:107 lid 1: de bevoegdheid ligt bij de algemene vergadering: zij is niet aan het bestuur of een ander gegeven en valt binnen wet en statuten. -/
@[artikel "2:107" 1]
def art2_107_bevoegd (toegekendAan : Option Vennootschapsorgaan) (binnenWetEnStatuten : Bool) : Bool := binnenWetEnStatuten && (toegekendAan.all (· == .algemeneVergadering))

/-- Art. 2:107 lid 2: bestuur en commissarissen moeten het antwoord geven, "tenzij een zwaarwichtig belang der vennootschap zich daartegen verzet". -/
@[artikel "2:107" 2]
def art2_107_lid2_antwoorden (gevraagdDoorVergadering zwaarwichtigBelangVerzet : Bool) : Bool := gevraagdDoorVergadering && !zwaarwichtigBelangVerzet

/-- **Wat niemand anders mag, mag de vergadering**, maar het werk van het bestuur kan zij niet naar zich toe trekken. -/
theorem art2_107_rest : art2_107_bevoegd none true = true ∧ art2_107_bevoegd (some .bestuur) true = false ∧ art2_107_bevoegd none false = false ∧ art2_107_bevoegd (some .algemeneVergadering) true = true ∧
    art2_107_lid2_antwoorden true false = true ∧ art2_107_lid2_antwoorden true true = false ∧ art2_107_lid2_antwoorden false false = false := by decide

/-! ## Het standpunt van de ondernemingsraad (art. 2:107a, 2:134a, 2:135 en 2:144a) -/

/-- De ondernemingsraad en een voorstel aan de algemene vergadering. -/
@[artikel "2:107a" 3, artikel "2:107a" 4, artikel "2:134a" 1, artikel "2:134a" 2, artikel "2:135" 2, artikel "2:135" 3, artikel "2:144a" 1, artikel "2:144a" 2]
structure Raadsstandpunt where
  /-- De vennootschap heeft krachtens wettelijke bepalingen een ondernemingsraad. -/
  eigenRaad : Bool
  /-- De onderneming van een dochter heeft er een. -/
  raadBijDochter : Bool := false
  /-- De werknemers van vennootschap en groepsmaatschappijen werken in meerderheid in Nederland. -/
  meerderheidInNederland : Bool := true
  /-- De raad kon "tijdig voor de datum van oproeping" een standpunt bepalen. -/
  gelegenheidVoorOproeping : Bool := false
  /-- Er is een standpunt; `some b`: het is al dan niet tegelijk met het voorstel aangeboden. -/
  standpuntMeegestuurd : Option Bool := none
  deriving DecidableEq, Repr

/-- Er is een ondernemingsraad die moet worden gehoord; die van een dochter telt alleen als de meeste werknemers in Nederland werken. -/
@[artikel "2:107a" 4, artikel "2:134a" 2, artikel "2:135" 3, artikel "2:144a" 2]
def Raadsstandpunt.teHoren (r : Raadsstandpunt) : Bool := r.eigenRaad || (r.raadBijDochter && r.meerderheidInNederland)

/-- Art. 2:107a lid 3, 2:134a lid 1, 2:135 lid 2 en 2:144a lid 1: het voorstel mag naar de algemene vergadering. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsstandpunt.magNaarVergadering (r : Raadsstandpunt) : Bool := !r.teHoren || (r.gelegenheidVoorOproeping && r.standpuntMeegestuurd.getD true)

/-- Wie het standpunt in de vergadering mag toelichten. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
inductive Raadsspreker where
  | voorzitter | aangewezenLid | anderLid
  deriving DecidableEq, Repr

/-- De voorzitter of een door hem aangewezen lid licht het standpunt toe. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsspreker.magToelichten (s : Raadsspreker) : Bool := s != .anderLid

/-- **De ondernemingsraad moet de kans krijgen, maar hoeft haar niet te pakken.** Zwijgt hij, dan gaat de vergadering gewoon door; zegt hij iets, dan moeten de aandeelhouders het lezen. Bij een internationaal concern met de meeste mensen in
het buitenland telt de raad van een dochter niet. -/
theorem raadsstandpunt_kans : Raadsstandpunt.magNaarVergadering { eigenRaad := true } = false ∧ Raadsstandpunt.magNaarVergadering { eigenRaad := true, gelegenheidVoorOproeping := true } = true ∧
    Raadsstandpunt.magNaarVergadering { eigenRaad := true, gelegenheidVoorOproeping := true, standpuntMeegestuurd := some false } = false ∧
    Raadsstandpunt.magNaarVergadering { eigenRaad := true, gelegenheidVoorOproeping := true, standpuntMeegestuurd := some true } = true ∧
    Raadsstandpunt.magNaarVergadering { eigenRaad := false, raadBijDochter := true } = false ∧ Raadsstandpunt.magNaarVergadering { eigenRaad := false, raadBijDochter := true, meerderheidInNederland := false } = true ∧
    Raadsstandpunt.magNaarVergadering { eigenRaad := true, meerderheidInNederland := false } = false ∧ Raadsstandpunt.magNaarVergadering { eigenRaad := false } = true ∧
    Raadsspreker.anderLid.magToelichten = false ∧ Raadsspreker.aangewezenLid.magToelichten = true ∧ Raadsspreker.voorzitter.magToelichten = true := by decide

/-! ## Grote besluiten van het bestuur (art. 2:107a) -/

/-- Een bestuursbesluit over een "belangrijke verandering van de identiteit of het karakter van de vennootschap of de onderneming". -/
@[artikel "2:107a" 1]
inductive Identiteitsbesluit where
  /-- a: overdracht van (vrijwel) de hele onderneming. `aanDerde`: niet aan een eigen dochter. -/
  | overdrachtOnderneming (vrijwelGeheel aanDerde : Bool)
  /-- b: duurzame samenwerking aangaan of verbreken. -/
  | samenwerking (ingrijpend : Bool)
  /-- c: een deelneming van deze waarde nemen of afstoten. -/
  | deelneming (waarde : Nat)
  /-- Iets anders; `belangrijk`: een even belangrijke verandering (oordeel). -/
  | anders (belangrijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:107a lid 1: goedkeuring van de algemene vergadering is nodig. `activa`: volgens de laatst vastgestelde (geconsolideerde) balans. -/
@[artikel "2:107a" 1]
def Identiteitsbesluit.goedkeuringNodig (activa : Nat) : Identiteitsbesluit → Bool
  | .overdrachtOnderneming g d => g && d
  | .samenwerking i => i
  | .deelneming w => decide (activa ≤ 3 * w)
  | .anders b => b

/-- Art. 2:107a lid 1 en 2: het besluit is intern in orde, en de vennootschap is naar buiten gebonden. -/
@[artikel "2:107a" 1, artikel "2:107a" 2]
def Identiteitsbesluit.gevolg (b : Identiteitsbesluit) (activa : Nat) (goedgekeurd bestuurVertegenwoordigt : Bool) : Bool × Bool := zonderGoedkeuring (b.goedkeuringNodig activa) goedgekeurd bestuurVertegenwoordigt

/-- **Een overname van een derde van de activa moet langs de aandeelhouders, bij een structuurvennootschap al vanaf een kwart van het vermogen langs de commissarissen.** Zonder goedkeuring is de nv wel gebonden aan wat het bestuur tekende. -/
theorem art2_107a_overname (k : Nat) : (Identiteitsbesluit.deelneming k).goedkeuringNodig (3 * k) = true ∧ (Identiteitsbesluit.deelneming k).goedkeuringNodig (3 * k + 1) = false ∧
    (Structuurbesluit.deelneming k).goedkeuringNodig true (4 * k) = true ∧ (Identiteitsbesluit.overdrachtOnderneming true true).gevolg k false true = (false, true) ∧ (Identiteitsbesluit.overdrachtOnderneming true false).goedkeuringNodig k = false ∧
    (Identiteitsbesluit.overdrachtOnderneming false true).goedkeuringNodig k = false ∧ (Identiteitsbesluit.samenwerking false).gevolg k false true = (true, true) ∧ (Identiteitsbesluit.samenwerking true).goedkeuringNodig k = true ∧
    (Identiteitsbesluit.anders true).goedkeuringNodig k = true := by
  simp [Identiteitsbesluit.goedkeuringNodig, Structuurbesluit.goedkeuringNodig, Identiteitsbesluit.gevolg, zonderGoedkeuring]

/-! ## Wanneer moet er een vergadering zijn (art. 2:108 en 2:108a) -/

/-- Art. 2:108: de laatste dag voor de jaarvergadering: zes maanden na het boekjaar, of eerder volgens de statuten. -/
@[artikel "2:108" 1, artikel "2:108" 2]
def art2_108_uiterlijk (eindeBoekjaar : Dag) (statutenMaanden : Option Nat) : Dag := Kalender.maandenLater eindeBoekjaar (min 6 (statutenMaanden.getD 6))

/-- Art. 2:108a: het eigen vermogen is gedaald tot de helft of minder van het gestorte en opgevraagde kapitaal. -/
@[artikel "2:108a"]
def Vermogensstand.halfVerloren (v : Vermogensstand) : Bool := decide (2 * v.eigenVermogen ≤ (v.gestortEnOpgevraagd : Int))

/-- Art. 2:108a: de crisisvergadering is op tijd: binnen drie maanden nadat dit voor het bestuur aannemelijk is. -/
@[artikel "2:108a"]
def art2_108a_voldaan (v : Vermogensstand) (aannemelijkOp : Dag) (vergadering : Option Dag) : Bool := !v.halfVerloren || binnenTermijn aannemelijkOp (.maanden 3) vergadering

/-- **Is de helft van het kapitaal weg, dan moeten de aandeelhouders binnen drie maanden bij elkaar komen.** De jaarvergadering kan niet later dan 30 juni, ook niet als de jaarrekening uitstel kreeg tot oktober. -/
theorem art2_108a_crisis : let d := Datum.nr ⟨2026, 9, 1⟩; let e := art2_10a_eindeBoekjaar 2025 none
    art2_108a_voldaan ⟨250, 500, 0⟩ d none = false ∧ art2_108a_voldaan ⟨251, 500, 0⟩ d none = true ∧ art2_108a_voldaan ⟨-10, 500, 0⟩ d (some (Datum.nr ⟨2026, 12, 1⟩)) = true ∧ art2_108a_voldaan ⟨250, 500, 0⟩ d (some (Datum.nr ⟨2026, 12, 2⟩)) = false ∧
    art2_108_uiterlijk e none = Datum.nr ⟨2026, 6, 30⟩ ∧ art2_108_uiterlijk e (some 5) = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_108_uiterlijk e (some 9) = Datum.nr ⟨2026, 6, 30⟩ ∧ art2_108_uiterlijk e none < art2_101_opmaakUiterlijk e .geen false 5 true := by
  decide +kernel

/-! ## Bijeenroepen, zelf of met een machtiging (art. 2:109–2:112) -/

/-- Art. 2:109: dit orgaan of deze persoon mag een vergadering bijeenroepen. -/
@[artikel "2:109"]
def art2_109_magBijeenroepen (o : Vennootschapsorgaan) (statutenGevenBevoegdheid : Bool) : Bool := o == .bestuur || o == .raadVanCommissarissen || statutenGevenBevoegdheid

/-- Aandeelhouders of certificaathouders die een vergadering willen. -/
@[artikel "2:110" 1, artikel "2:110" 2, artikel "2:110" 3, artikel "2:111" 1]
structure Vergaderverzoek where
  /-- Het kapitaal dat zij samen vertegenwoordigen, certificaten meegeteld. -/
  kapitaal : Nat
  geplaatst : Nat
  /-- Een lagere drempel uit de statuten, als bedrag. -/
  statutenDrempel : Option Nat := none
  /-- De dag van het verzoek aan bestuur en commissarissen, met nauwkeurige opgave van de onderwerpen. `elektronisch`: vastgelegd in een e-mail; dat is schriftelijk, tenzij de statuten anders bepalen. -/
  verzochtOp : Option Dag
  elektronisch : Bool := false
  statutenWeigerenElektronisch : Bool := false
  /-- De dag waarop de vergadering volgens de genomen maatregelen wordt gehouden. -/
  vergaderingOp : Option Dag := none
  notering : Notering := .geen
  /-- Zij hebben een redelijk belang (art. 2:111 lid 1). -/
  redelijkBelang : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:110 lid 1: de houders vertegenwoordigen genoeg: een tiende van het geplaatste kapitaal, of de lagere drempel uit de statuten. -/
@[artikel "2:110" 1, artikel "2:110" 2]
def Vergaderverzoek.genoeg (v : Vergaderverzoek) : Bool := decide (v.geplaatst ≤ 10 * v.kapitaal) || v.statutenDrempel.any fun d => decide (d ≤ v.kapitaal)

/-- Art. 2:110 lid 1 en 3 en 2:111 lid 1: de voorzieningenrechter verleent de machtiging: het verzoek was in de juiste vorm gedaan en de vergadering kon niet binnen zes weken worden gehouden (acht weken bij een beursvennootschap). -/
@[artikel "2:110" 1, artikel "2:110" 3, artikel "2:111" 1]
def Vergaderverzoek.machtiging (v : Vergaderverzoek) : Bool :=
  v.genoeg && v.redelijkBelang && !(v.elektronisch && v.statutenWeigerenElektronisch) && v.verzochtOp.any fun d => !binnenTermijn d (.weken (if v.notering.beurs then 8 else 6)) v.vergaderingOp

/-- Art. 2:111 lid 2: de oproeping krachtens machtiging is geldig als zij de machtiging noemt, ook als die ten onrechte was verleend. -/
@[artikel "2:111" 2]
def art2_111_lid2_geldig (vermeldtMachtiging _terechtVerleend : Bool) : Bool := vermeldtMachtiging

/-- Wat na de beschikking nog openstaat (art. 2:111 lid 3). -/
@[artikel "2:111" 3]
inductive Rechtsmiddel where
  | hogerBeroep | cassatie | cassatieInHetBelangDerWet
  deriving DecidableEq, Repr

/-- Art. 2:111 lid 3: alleen cassatie in het belang der wet. -/
@[artikel "2:111" 3]
def art2_111_lid3_open (r : Rechtsmiddel) : Bool := r == .cassatieInHetBelangDerWet

/-- Art. 2:112: iedere aandeelhouder of certificaathouder, hoe klein ook, kan worden gemachtigd als een verplichte vergadering uitblijft. `uiterlijk`: de laatste dag volgens art. 2:108, 2:108a of de statuten. -/
@[artikel "2:112"]
def art2_112_machtiging (uiterlijk vandaag : Dag) (gehouden : Bool) : Bool := decide (uiterlijk < vandaag) && !gehouden

/-- **Wie een tiende heeft, kan via de rechter een vergadering afdwingen als het bestuur zes weken niets doet.** Blijft de verplichte jaarvergadering uit, dan kan zelfs iemand met één aandeel dat. -/
theorem art2_110_tiende : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Vergaderverzoek := { kapitaal := 10, geplaatst := 100, verzochtOp := some d }
    v.machtiging = true ∧ ({ v with kapitaal := 9 } : Vergaderverzoek).machtiging = false ∧ ({ v with kapitaal := 5, statutenDrempel := some 5 } : Vergaderverzoek).machtiging = true ∧ ({ v with kapitaal := 4, statutenDrempel := some 5 } : Vergaderverzoek).machtiging = false ∧
    ({ v with vergaderingOp := some (d + 42) } : Vergaderverzoek).machtiging = false ∧ ({ v with vergaderingOp := some (d + 43) } : Vergaderverzoek).machtiging = true ∧
    ({ v with vergaderingOp := some (d + 56), notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging = false ∧ ({ v with vergaderingOp := some (d + 57), notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging = true ∧
    ({ v with vergaderingOp := some (d + 56), notering := .multilateraleHandelsfaciliteit } : Vergaderverzoek).machtiging = true ∧ ({ v with redelijkBelang := false } : Vergaderverzoek).machtiging = false ∧ ({ v with verzochtOp := none } : Vergaderverzoek).machtiging = false ∧
    ({ v with elektronisch := true } : Vergaderverzoek).machtiging = true ∧ ({ v with elektronisch := true, statutenWeigerenElektronisch := true } : Vergaderverzoek).machtiging = false ∧ ({ v with statutenWeigerenElektronisch := true } : Vergaderverzoek).machtiging = true ∧
    art2_112_machtiging d (d + 1) false = true ∧ art2_112_machtiging d d false = false ∧ art2_112_machtiging d (d + 1) true = false := by decide +kernel

/-- **Een besluit op een vergadering die de rechter toestond, blijft staan, ook als de rechter zich vergiste.** Een gewone aandeelhouder mag zonder rechter alleen bijeenroepen als de statuten dat zeggen. -/
theorem art2_111_vergissing (t : Bool) : art2_111_lid2_geldig true t = true ∧ art2_111_lid2_geldig false t = false ∧ art2_111_lid3_open .hogerBeroep = false ∧ art2_111_lid3_open .cassatie = false ∧ art2_111_lid3_open .cassatieInHetBelangDerWet = true ∧
    art2_109_magBijeenroepen .bestuur false = true ∧ art2_109_magBijeenroepen .raadVanCommissarissen false = true ∧ art2_109_magBijeenroepen .buitenstaander false = false ∧ art2_109_magBijeenroepen .buitenstaander true = true := by cases t <;> decide

/-! ## De oproeping (art. 2:113–2:115) -/

/-- Hoe iemand voor de vergadering is opgeroepen. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:113" 6]
inductive Oproepmiddel where
  | landelijkDagblad
  /-- Brief aan het adres in het register. -/
  | brief
  /-- E-mail naar het adres dat hij daarvoor opgaf. `leesbaarEnReproduceerbaar`. -/
  | email (stemdeIn leesbaarEnReproduceerbaar : Bool)
  /-- Een aankondiging op internet, tot de vergadering rechtstreeks en permanent toegankelijk. -/
  | website
  deriving DecidableEq, Repr

/-- Wie wordt opgeroepen, en wat de statuten over de wijze bepalen. -/
@[artikel "2:113" 1, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5]
structure Opgeroepene where
  /-- Houder van aandelen op naam; anders van aandelen aan toonder. -/
  opNaam : Bool
  /-- Houder van een certificaat dat met medewerking is uitgegeven. -/
  certificaathouder : Bool := false
  statutenBrief : Bool := false
  statutenWebsite : Bool := false
  statutenGeenEmail : Bool := false
  notering : Notering := .geen
  deriving DecidableEq, Repr

/-- Art. 2:113 lid 2–6: zo kan hij worden opgeroepen. Een beursvennootschap doet het op haar website in plaats van in de krant; brief en e-mail blijven mogelijk. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:113" 6]
def Opgeroepene.kan (o : Opgeroepene) : Oproepmiddel → Bool
  | .landelijkDagblad => !o.notering.beurs
  | .brief => o.opNaam && !o.certificaathouder && o.statutenBrief
  | .email i l => i && l && !o.statutenGeenEmail && (o.opNaam || o.certificaathouder)
  | .website => o.notering.beurs || (o.statutenWebsite && (!o.opNaam || o.certificaathouder))

/-- **Een gewone nv zet haar vergadering in de krant, een beursfonds op zijn website.** Een e-mail kan alleen als de houder instemde. De houder van aandelen aan toonder is niet per e-mail te bereiken, omdat de nv hem niet kent. -/
theorem art2_113_krant : let o : Opgeroepene := { opNaam := true }
    o.kan .landelijkDagblad = true ∧ o.kan .brief = false ∧ ({ o with statutenBrief := true } : Opgeroepene).kan .brief = true ∧ ({ o with statutenBrief := true, certificaathouder := true } : Opgeroepene).kan .brief = false ∧
    ({ opNaam := false, statutenBrief := true } : Opgeroepene).kan .brief = false ∧ o.kan (.email true true) = true ∧ o.kan (.email false true) = false ∧ o.kan (.email true false) = false ∧ ({ o with statutenGeenEmail := true } : Opgeroepene).kan (.email true true) = false ∧
    ({ opNaam := false } : Opgeroepene).kan (.email true true) = false ∧ ({ opNaam := false, certificaathouder := true } : Opgeroepene).kan (.email true true) = true ∧ o.kan .website = false ∧ ({ o with statutenWebsite := true } : Opgeroepene).kan .website = false ∧
    ({ opNaam := false, statutenWebsite := true } : Opgeroepene).kan .website = true ∧ ({ o with statutenWebsite := true, certificaathouder := true } : Opgeroepene).kan .website = true ∧
    ({ o with notering := .gereglementeerdeMarkt } : Opgeroepene).kan .website = true ∧ ({ o with notering := .gereglementeerdeMarkt } : Opgeroepene).kan .landelijkDagblad = false ∧
    ({ o with notering := .multilateraleHandelsfaciliteit } : Opgeroepene).kan .landelijkDagblad = true := by decide

/-- Wat de oproeping vermeldt. -/
@[artikel "2:114" 1]
inductive Oproepgegeven where
  /-- a -/ | onderwerpen
  /-- b -/ | plaatsEnTijd
  /-- c -/ | procedureVolmacht
  /-- d: bij een beursvennootschap: deelname en stemmen op afstand, als dat volgens art. 2:117a kan. -/ | procedureElektronisch
  /-- d: het adres van de website. -/ | websiteadres
  deriving DecidableEq, Repr

/-- Art. 2:114 lid 1 en 4: de oproeping is volledig. Buiten de beurs mag zij voor de onderwerpen en de volmacht verwijzen naar het kantoor. -/
@[artikel "2:114" 1, artikel "2:114" 4]
def art2_114_volledig (notering : Notering) (elektronischeDeelname verwijstNaarKantoor : Bool) (vermeld : List Oproepgegeven) : Bool :=
  let altijd := Oproepgegeven.plaatsEnTijd :: if verwijstNaarKantoor && !notering.beurs then [] else [.onderwerpen, .procedureVolmacht]
  (altijd ++ if notering.beurs then Oproepgegeven.websiteadres :: (if elektronischeDeelname then [Oproepgegeven.procedureElektronisch] else []) else []).all vermeld.contains

vereist WetOpHetFinancieelToezicht art "5:25ka" voor art2_114_volledig omdat "art. 2:114 lid 1 onder d: de website van de vennootschap"

/-- Art. 2:114 lid 3: een verplichte mededeling aan de vergadering is gedaan: in de oproeping, of in een stuk op kantoor waarnaar zij verwijst. -/
@[artikel "2:114" 3]
def art2_114_lid3_meegedeeld (inOproeping inStukOpKantoor oproepingNoemtStuk : Bool) : Bool := inOproeping || (inStukOpKantoor && oproepingNoemtStuk)

/-- Hoeveel dagen voor de vergadering de oproeping er ten minste is (art. 2:115 lid 1–3 en 5): vijftien, bij een beursvennootschap 42, en tien als de statuten van een bank of centrale tegenpartij in moeilijkheden dat toestaan om met nieuwe
aandelen een afwikkeling te voorkomen. -/
@[artikel "2:115" 1, artikel "2:115" 2, artikel "2:115" 3, artikel "2:115" 5]
def art2_115_oproepdagen (notering : Notering) (noodemissieVolgensStatuten : Bool) : Nat := if noodemissieVolgensStatuten then 10 else if notering.beurs then 42 else 15

vereist WetOpHetFinancieelToezicht art "3a:2" voor art2_115_oproepdagen omdat "art. 2:115 lid 3: welke entiteiten"
vereist WetOpHetFinancieelToezicht art "3a:18" lid 1 voor art2_115_oproepdagen omdat "art. 2:115 lid 3: de voorwaarden voor afwikkeling"
vereist WetOpHetFinancieelToezicht art "1:75a" voor art2_115_oproepdagen omdat "art. 2:115 lid 3: de voorwaarden om maatregelen op te leggen"

/-- Art. 2:115 lid 4: zo'n bepaling komt met twee derde van de stemmen in de statuten. -/
@[artikel "2:115" 4]
def art2_115_lid4_aangenomen (s : Stemming) : Bool := s.tweeDerden

/-- Een vergadering en een besluit daarin. -/
@[artikel "2:114" 2, artikel "2:115" 1, artikel "2:115" 2, artikel "2:116"]
structure Vergaderbesluit where
  /-- De dag van de oproeping; `none`: niet opgeroepen. -/
  opgeroepen : Option Dag
  vergadering : Dag
  /-- Krachtens rechterlijke machtiging bepaalde de voorzieningenrechter de termijn (art. 2:111 lid 1): zoveel dagen. -/
  termijnRechter : Option Nat := none
  notering : Notering := .geen
  noodemissie : Bool := false
  /-- Het onderwerp is op tijd aangekondigd. -/
  onderwerpAangekondigd : Bool := true
  /-- Gehouden in Nederland, op de plaats uit de statuten of anders in de woonplaats van de nv. -/
  juistePlaats : Bool := true
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:114 lid 2, 2:115 en 2:116: er kan een wettig besluit worden genomen. Is er te laat of niet opgeroepen, of was het onderwerp niet aangekondigd, dan alleen met algemene stemmen van het hele kapitaal; op een verkeerde plaats is het genoeg dat
het hele kapitaal er is. -/
@[artikel "2:114" 2, artikel "2:115" 1, artikel "2:115" 2, artikel "2:116"]
def Vergaderbesluit.wettig (b : Vergaderbesluit) : Bool :=
  let opTijd := b.opgeroepen.any fun d => decide (d + b.termijnRechter.getD (art2_115_oproepdagen b.notering b.noodemissie) ≤ b.vergadering)
  ((opTijd && b.onderwerpAangekondigd) || b.stemming.eenstemmigVoltallig) && (b.juistePlaats || decide (b.stemming.geplaatst ≤ b.stemming.vertegenwoordigd))

/-- **Een verrassing op de agenda kan alleen als iedereen er is en iedereen ja zegt.** Te laat oproepen heeft hetzelfde gevolg. Op Ibiza vergaderen kan als niemand ontbreekt; daar is een gewone meerderheid genoeg. -/
theorem art2_115_verrassing : let v := Datum.nr ⟨2026, 9, 30⟩
    let s : Stemming := { voor := 60, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }
    let b : Vergaderbesluit := { opgeroepen := some (v - 15), vergadering := v, stemming := s }
    b.wettig = true ∧ ({ b with opgeroepen := some (v - 14) } : Vergaderbesluit).wettig = false ∧ ({ b with opgeroepen := none } : Vergaderbesluit).wettig = false ∧ ({ b with opgeroepen := none, stemming := { s with voor := 100 } } : Vergaderbesluit).wettig = true ∧
    ({ b with opgeroepen := none, stemming := { s with voor := 100, vertegenwoordigd := 99 } } : Vergaderbesluit).wettig = false ∧ ({ b with onderwerpAangekondigd := false } : Vergaderbesluit).wettig = false ∧
    ({ b with juistePlaats := false } : Vergaderbesluit).wettig = true ∧ ({ b with juistePlaats := false, stemming := { s with vertegenwoordigd := 99 } } : Vergaderbesluit).wettig = false ∧
    ({ b with notering := .gereglementeerdeMarkt } : Vergaderbesluit).wettig = false ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 42) } : Vergaderbesluit).wettig = true ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 41) } : Vergaderbesluit).wettig = false ∧
    ({ b with notering := .gereglementeerdeMarkt, noodemissie := true, opgeroepen := some (v - 10) } : Vergaderbesluit).wettig = true ∧ ({ b with noodemissie := true, opgeroepen := some (v - 9) } : Vergaderbesluit).wettig = false ∧
    ({ b with termijnRechter := some 5, opgeroepen := some (v - 5) } : Vergaderbesluit).wettig = true ∧ art2_115_lid4_aangenomen s = false := by decide +kernel

/-- **Een besluit zonder geldige oproeping is niet zomaar nietig**: het is een gebrek in de totstandkoming, dus vernietigbaar (art. 2:15), en wie een jaar niets doet, moet ermee leven. -/
theorem art2_115_vernietigbaar (b : Vergaderbesluit) (h : b.wettig = false) : Besluitgebreken.geldigheid { totstandkomingsgebrek := !b.wettig } = .vernietigbaar := by rw [h]; decide

/-- **De agenda mag buiten de beurs op kantoor liggen**, maar plaats en tijd moeten altijd in de oproeping staan. -/
theorem art2_114_agenda : art2_114_volledig .geen false true [.plaatsEnTijd] = true ∧ art2_114_volledig .gereglementeerdeMarkt false true [.plaatsEnTijd, .websiteadres] = false ∧ art2_114_volledig .geen false false [.plaatsEnTijd, .onderwerpen] = false ∧
    art2_114_volledig .geen false false [.plaatsEnTijd, .procedureVolmacht] = false ∧ art2_114_volledig .geen true false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht] = true ∧ art2_114_volledig .geen false true [.onderwerpen, .procedureVolmacht] = false ∧
    art2_114_volledig .gereglementeerdeMarkt false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .websiteadres] = true ∧ art2_114_volledig .gereglementeerdeMarkt true false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .websiteadres] = false ∧
    art2_114_volledig .gereglementeerdeMarkt false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht] = false ∧ art2_114_lid3_meegedeeld false true false = false ∧ art2_114_lid3_meegedeeld false true true = true ∧ art2_114_lid3_meegedeeld true false false = true ∧
    art2_114_lid3_meegedeeld false false true = false := by decide

/-! ## Een onderwerp op de agenda zetten (art. 2:114a) -/

/-- Een verzoek om een onderwerp te behandelen. -/
@[artikel "2:114a" 1, artikel "2:114a" 2, artikel "2:114a" 3]
structure Agendaverzoek where
  kapitaal : Nat
  geplaatst : Nat
  ontvangen : Dag
  /-- Met redenen, of met een voorstel voor een besluit. -/
  metRedenenOfVoorstel : Bool := true
  /-- Een lager deel van het kapitaal volgens de statuten: een op zoveel. -/
  statutenNoemer : Option Nat := none
  /-- Een kortere indieningstermijn volgens de statuten, in dagen. -/
  statutenDagen : Option Nat := none
  /-- Schriftelijk, ook elektronisch als de statuten dat niet uitsluiten. -/
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:114a lid 1: hun deel van het kapitaal is genoeg: drie honderdste, of minder volgens de statuten. -/
@[artikel "2:114a" 1, artikel "2:114a" 2]
def Agendaverzoek.genoeg (a : Agendaverzoek) : Bool := decide (3 * a.geplaatst ≤ 100 * a.kapitaal) || a.statutenNoemer.any fun n => decide (a.geplaatst ≤ n * a.kapitaal)

/-- Art. 2:114a: het onderwerp moet in de oproeping: het verzoek kwam uiterlijk op de zestigste dag voor de vergadering binnen. -/
@[artikel "2:114a" 1, artikel "2:114a" 2, artikel "2:114a" 3]
def Agendaverzoek.moetOpAgenda (a : Agendaverzoek) (vergadering : Dag) : Bool :=
  a.genoeg && a.metRedenenOfVoorstel && a.schriftelijk && decide (a.ontvangen + min 60 (a.statutenDagen.getD 60) ≤ vergadering)

/-- **Drie procent is genoeg voor de agenda, tien procent voor een eigen vergadering.** Wie op dag 59 komt, moet wachten tot de volgende keer. -/
theorem art2_114a_drieProcent : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Agendaverzoek := { kapitaal := 3, geplaatst := 100, ontvangen := v - 60 }
    a.moetOpAgenda v = true ∧ ({ a with kapitaal := 2 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with ontvangen := v - 59 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with kapitaal := 1, statutenNoemer := some 100 } : Agendaverzoek).moetOpAgenda v = true ∧
    ({ a with kapitaal := 1, statutenNoemer := some 99 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with ontvangen := v - 30, statutenDagen := some 30 } : Agendaverzoek).moetOpAgenda v = true ∧ ({ a with ontvangen := v - 60, statutenDagen := some 90 } : Agendaverzoek).moetOpAgenda v = true ∧
    ({ a with metRedenenOfVoorstel := false } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with schriftelijk := false } : Agendaverzoek).moetOpAgenda v = false ∧
    Vergaderverzoek.genoeg { kapitaal := 3, geplaatst := 100, verzochtOp := none } = false := by decide +kernel

/-! ## De bedenktijd (art. 2:114b) -/

/-- Waarom het bestuur bedenktijd neemt. -/
@[artikel "2:114b" 2]
inductive Bedenkgrond where
  /-- a: houders vragen om bestuurders of commissarissen te benoemen, schorsen of ontslaan, of de statuten daarover te wijzigen. -/
  | personeelsvoorstel
  /-- b: een openbaar bod. `overeenstemming`: met de vennootschap. -/
  | openbaarBod (overeenstemming : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Het besluit van het bestuur om bedenktijd te nemen. -/
@[artikel "2:114b" 1, artikel "2:114b" 2, artikel "2:114b" 3]
structure Bedenktijdbesluit where
  notering : Notering
  /-- De nv maakt gebruik van art. 2:359b lid 1 onder a. -/
  gebruikt359b : Bool := false
  grond : Bedenkgrond
  /-- Het bestuur vindt het verzoek of bod "wezenlijk in strijd" met het belang van de vennootschap en haar onderneming. -/
  wezenlijkInStrijd : Bool := true
  gemotiveerd : Bool := true
  /-- Goedkeuring van de raad van commissarissen; `none`: die is er niet. -/
  raadKeurtGoed : Option Bool := some true
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 1–3: de bedenktijd is geldig ingeroepen. -/
@[artikel "2:114b" 1, artikel "2:114b" 2, artikel "2:114b" 3]
def Bedenktijdbesluit.geldig (b : Bedenktijdbesluit) : Bool :=
  b.notering.ruim && !b.gebruikt359b && (match b.grond with | .personeelsvoorstel => true | .openbaarBod o => !o | .anders => false) && b.wezenlijkInStrijd && b.gemotiveerd && b.raadKeurtGoed.getD true

/-- Vanaf wanneer de bedenktijd wordt gerekend, en wat haar eerder beëindigt. -/
@[artikel "2:114b" 5]
inductive Bedenkbegin where
  /-- De laatste dag waarop een agendaverzoek voor de eerstvolgende vergadering binnen moest zijn. -/
  | uiterlijkeIndiening (op : Dag)
  /-- De dag waarop het bod is uitgebracht. -/
  | bodUitgebracht (op : Dag)
  /-- De dag waarop de voorzieningenrechter houders machtigde (art. 2:111). -/
  | machtigingVerleend (op : Dag)
  deriving DecidableEq, Repr

/-- De eerste dag van de bedenktijd. -/
@[artikel "2:114b" 5]
def Bedenkbegin.eersteDag : Bedenkbegin → Dag
  | .uiterlijkeIndiening d | .bodUitgebracht d => d + 1
  | .machtigingVerleend d => d

/-- Art. 2:114b lid 5: de laatste dag: hooguit 250 dagen, eerder als het bestuur (of de ondernemingskamer) dat beslist, en uiterlijk op de dag na de gestanddoening van een bod. -/
@[artikel "2:114b" 5]
def Bedenkbegin.laatsteDag (b : Bedenkbegin) (dagen : Nat) (eerderBeeindigd gestandGedaan : Option Dag) : Dag :=
  let vol := b.eersteDag + (min dagen 250 - 1)
  min vol (min (eerderBeeindigd.getD vol) (gestandGedaan.elim vol (· + 1)))

/-- Een bevoegdheid van de algemene vergadering. -/
@[artikel "2:114b" 6]
inductive Vergaderbevoegdheid where
  /-- Art. 2:121 lid 1. `overPersonen`: over benoeming, schorsing of ontslag. -/
  | statutenWijzigen (overPersonen : Bool)
  /-- Art. 2:132, 2:134, 2:142 en 2:144. -/
  | benoemenSchorsenOntslaan
  /-- Art. 2:161a. -/
  | vertrouwenOpzeggen
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 6: de bevoegdheid is tijdens de bedenktijd opgeschort, tenzij de vennootschap het punt zelf ter stemming op de agenda zette. -/
@[artikel "2:114b" 6]
def Vergaderbevoegdheid.opgeschort (v : Vergaderbevoegdheid) (inBedenktijd doorVennootschapTerStemming : Bool) : Bool :=
  inBedenktijd && !doorVennootschapTerStemming && match v with
    | .statutenWijzigen p => p
    | .benoemenSchorsenOntslaan | .vertrouwenOpzeggen => true
    | .andere => false

/-- Waarom de ondernemingskamer de bedenktijd beëindigt (art. 2:114b lid 4). -/
@[artikel "2:114b" 4]
inductive Bedenktijdeinde where
  /-- a: het bestuur kon in redelijkheid niet tot zijn oordeel komen. -/ | oordeelOnredelijk
  /-- b: voortduren draagt redelijkerwijs niet meer bij aan een zorgvuldig beleid. -/ | nietLangerNuttig
  /-- c: een andere maatregel met hetzelfde doel is actief en ondanks een schriftelijk verzoek niet gestopt. -/ | andereMaatregel
  /-- De houders zijn het er niet mee eens. -/ | nietEens
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 4: de ondernemingskamer moet het verzoek toewijzen. De verzoekers konden bij het inroepen een onderwerp op de agenda zetten (art. 2:114a); certificaathouders
tellen als aandeelhouders (lid 10). -/
@[artikel "2:114b" 4, artikel "2:114b" 10]
def Bedenktijdeinde.toewijzen (g : Bedenktijdeinde) (verzoekers : Agendaverzoek) : Bool := verzoekers.genoeg && g != .nietEens

/-- Art. 2:114b lid 7–9: wat het bestuur in en na de bedenktijd deed. -/
@[artikel "2:114b" 7, artikel "2:114b" 8, artikel "2:114b" 9]
structure Bedenkbeleid where
  /-- De houders met ten minste drie procent en de ondernemingsraad zijn geraadpleegd. -/
  geraadpleegd : Bool := true
  /-- Hun standpunten staan op de website, voor zover zij daarmee instemden. -/
  standpuntenOpWebsite : Bool := true
  verslagTerInzageEnOpWebsite : Option Dag
  /-- Het verslag staat als bespreekpunt in de oproeping voor de eerstvolgende vergadering. -/
  opAgenda : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 7–9: het bestuur voldeed; het verslag was er uiterlijk een week na de laatste dag. -/
@[artikel "2:114b" 7, artikel "2:114b" 8, artikel "2:114b" 9]
def Bedenkbeleid.voldoet (b : Bedenkbeleid) (laatsteDag : Dag) : Bool :=
  b.geraadpleegd && b.standpuntenOpWebsite && b.opAgenda && b.verslagTerInzageEnOpWebsite.any fun d => (AlgemeneTermijnenwet.einddag laatsteDag (.weken 1)).any (d ≤ ·)

/-- **Een beursbestuur dat dreigt te worden weggestuurd, kan 250 dagen op de rem trappen**, maar niet bij een bod waar het zelf mee instemde, en niet zonder zijn commissarissen. Een nv zonder notering kan het niet. -/
theorem art2_114b_rem : let b : Bedenktijdbesluit := { notering := .gereglementeerdeMarkt, grond := .personeelsvoorstel }
    b.geldig = true ∧ ({ b with grond := .openbaarBod false } : Bedenktijdbesluit).geldig = true ∧ ({ b with grond := .openbaarBod true } : Bedenktijdbesluit).geldig = false ∧ ({ b with grond := .anders } : Bedenktijdbesluit).geldig = false ∧ ({ b with notering := .geen } : Bedenktijdbesluit).geldig = false ∧
    ({ b with notering := .vergelijkbaarBuitenEU } : Bedenktijdbesluit).geldig = true ∧ ({ b with raadKeurtGoed := some false } : Bedenktijdbesluit).geldig = false ∧ ({ b with raadKeurtGoed := none } : Bedenktijdbesluit).geldig = true ∧
    ({ b with wezenlijkInStrijd := false } : Bedenktijdbesluit).geldig = false ∧ ({ b with gemotiveerd := false } : Bedenktijdbesluit).geldig = false ∧ ({ b with gebruikt359b := true } : Bedenktijdbesluit).geldig = false := by decide

/-- **De klok begint op dag 59 voor de vergadering, zodat de vergadering zelf al in de bedenktijd valt.** Het ontslag kan dan niet, tenzij het bestuur het zelf op de agenda zet. Gewone besluiten gaan door. -/
theorem art2_114b_klok : let v := Datum.nr ⟨2026, 9, 30⟩; let begin_ := Bedenkbegin.uiterlijkeIndiening (v - 60)
    begin_.eersteDag = v - 59 ∧ begin_.laatsteDag 400 none none = v - 60 + 250 ∧ v ≤ begin_.laatsteDag 250 none none ∧ begin_.laatsteDag 250 (some v) none = v ∧ begin_.laatsteDag 250 none (some v) = v + 1 ∧ begin_.laatsteDag 100 none none = v - 60 + 100 ∧
    (Bedenkbegin.machtigingVerleend v).eersteDag = v ∧ (Bedenkbegin.bodUitgebracht v).eersteDag = v + 1 ∧
    Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort true false = true ∧ Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort true true = false ∧ Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort false false = false ∧
    Vergaderbevoegdheid.vertrouwenOpzeggen.opgeschort true false = true ∧ (Vergaderbevoegdheid.statutenWijzigen false).opgeschort true false = false ∧ (Vergaderbevoegdheid.statutenWijzigen true).opgeschort true false = true ∧ Vergaderbevoegdheid.andere.opgeschort true false = false := by
  decide +kernel

/-- **Drie procent van de aandeelhouders kan de rem door de ondernemingskamer laten lossen, maar niet door alleen boos te zijn.** Na afloop moet het bestuur binnen een week vertellen wat het met de tijd deed. -/
theorem art2_114b_lossen : let d := Datum.nr ⟨2026, 9, 1⟩; let a (k : Nat) : Agendaverzoek := { kapitaal := k, geplaatst := 100, ontvangen := 0 }
    Bedenktijdeinde.oordeelOnredelijk.toewijzen (a 3) = true ∧ Bedenktijdeinde.oordeelOnredelijk.toewijzen (a 2) = false ∧ Bedenktijdeinde.nietEens.toewijzen (a 50) = false ∧ Bedenktijdeinde.andereMaatregel.toewijzen (a 3) = true ∧ Bedenktijdeinde.nietLangerNuttig.toewijzen (a 3) = true ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some (d + 7) } d = true ∧ Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some (d + 8) } d = false ∧ Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := none } d = false ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, geraadpleegd := false } d = false ∧ Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, standpuntenOpWebsite := false } d = false ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, opAgenda := false } d = false := by decide +kernel

/-! ## Grenzen -/

/-- **Voor een eigen vergadering is 9,9 procent te weinig, voor de agenda 2,99 procent.** -/
theorem art2_110_en_114a_grens : Vergaderverzoek.genoeg { kapitaal := 99, geplaatst := 1000, verzochtOp := none } = false ∧ Agendaverzoek.genoeg { kapitaal := 299, geplaatst := 10000, ontvangen := 0 } = false ∧ Agendaverzoek.genoeg { kapitaal := 300, geplaatst := 10000, ontvangen := 0 } = true := by decide

end Wetgeving.BurgerlijkWetboek
