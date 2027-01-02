import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.CooperatieToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVermogen

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 4: de algemene vergadering bijeenroepen (art. 2:107–2:116)

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>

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
  /-- Er is een standpunt (bij meer raden: van alle samen, `Radenveld.gezamenlijkStandpunt`); `some b`: het is al dan niet
  tegelijk met het voorstel aangeboden. -/
  standpuntMeegestuurd : Option Bool := none
  deriving DecidableEq, Repr

/-- Er is een ondernemingsraad die moet worden gehoord; die van een dochter telt alleen als de meeste werknemers in Nederland werken. -/
@[artikel "2:107a" 4, artikel "2:134a" 2, artikel "2:135" 3, artikel "2:144a" 2, artikel "2:114b" 7]
def Raadsstandpunt.teHoren (r : Raadsstandpunt) : Bool := r.eigenRaad || (r.raadBijDochter && r.meerderheidInNederland)

/-- Art. 2:107a lid 3, 2:134a lid 1, 2:135 lid 2 en 2:144a lid 1: het voorstel mag naar de algemene vergadering. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsstandpunt.magNaarVergadering (r : Raadsstandpunt) : Bool := !r.teHoren || (r.gelegenheidVoorOproeping && r.standpuntMeegestuurd.getD true)

/-- Art. 2:107a lid 3, laatste zin: "Het ontbreken van dat standpunt tast de besluitvorming … niet aan" (ook art. 2:134a lid 1, 2:135
lid 2 en 2:144a lid 1). Dat geldt ook als de raad geen gelegenheid kreeg of te laat, en dus ook als zijn standpunt er toch bij lag. Een standpunt dat er
wel is maar is achtergehouden, ontbreekt niet; daarvoor geldt deze zin niet. -/
@[artikel "2:107a" 3, artikel "2:134a" 1, artikel "2:135" 2, artikel "2:144a" 1]
def Raadsstandpunt.besluitOnaangetast (r : Raadsstandpunt) : Bool := !r.teHoren || r.standpuntMeegestuurd != some false

/-- Art. 2:107a lid 4: "Is er meer dan één ondernemingsraad, dan wordt de bevoegdheid door deze raden gezamenlijk uitgeoefend"; is er een
centrale ondernemingsraad, dan heeft die haar alleen. `meedoend`: de raden die achter het standpunt staan. -/
@[artikel "2:107a" 4, artikel "2:134a" 2, artikel "2:135" 3, artikel "2:144a" 2]
def Radenveld.gezamenlijkStandpunt (r : Radenveld) (meedoend : List Nat) : Bool :=
  !r.bevoegd.isEmpty && r.bevoegd.all meedoend.contains

/-- **Een voorstel dat te vroeg op tafel kwam, levert toch een geldig besluit op**, maar een achtergehouden standpunt valt daar niet onder.
Twee raden spreken samen, anders dan bij het bezwaar van art. 2:63f lid 11; is er een centrale raad, dan spreekt die alleen. -/
theorem art2_107a_zonderStandpunt : let r : Raadsstandpunt := { eigenRaad := true }
    r.magNaarVergadering = false ∧ r.besluitOnaangetast = true ∧ ({ r with standpuntMeegestuurd := some true } : Raadsstandpunt).besluitOnaangetast = true ∧
    ({ r with eigenRaad := false, standpuntMeegestuurd := some false } : Raadsstandpunt).besluitOnaangetast = true ∧
    ({ r with gelegenheidVoorOproeping := true, standpuntMeegestuurd := some false } : Raadsstandpunt).besluitOnaangetast = false ∧
    ({ r with gelegenheidVoorOproeping := true, standpuntMeegestuurd := some true } : Raadsstandpunt).besluitOnaangetast = true ∧
    Radenveld.gezamenlijkStandpunt ⟨[1, 2], none⟩ [1] = false ∧ Radenveld.gezamenlijkStandpunt ⟨[1, 2], none⟩ [2, 1] = true ∧
    art2_63f_lid11_magBesluiten ⟨[1, 2], none⟩ 1 true = true ∧ Radenveld.gezamenlijkStandpunt ⟨[1, 2], some 3⟩ [3] = true ∧
    Radenveld.gezamenlijkStandpunt ⟨[1, 2], some 3⟩ [1, 2] = false ∧ Radenveld.gezamenlijkStandpunt ⟨[], none⟩ [1] = false := by decide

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
  /-- b: samenwerking door de vennootschap of een dochter aangaan of verbreken. `ingrijpend`: "van ingrijpende betekenis … voor de vennootschap". -/
  | samenwerking (duurzaam ingrijpend : Bool)
  /-- c: een deelneming van deze waarde nemen of afstoten, "door haar of een dochtermaatschappij". -/
  | deelneming (waarde : Nat) (doorHaarOfDochter : Bool := true)
  /-- Iets anders; `belangrijk`: een even belangrijke verandering (oordeel). -/
  | anders (belangrijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:107a lid 1 onder c: de activa waarmee wordt vergeleken: "volgens de balans met toelichting of, indien de vennootschap een
geconsolideerde balans opstelt, volgens de geconsolideerde balans", uit de laatst vastgestelde jaarrekening. -/
@[artikel "2:107a" 1]
def art2_107a_activa (enkelvoudig : Nat) (geconsolideerd : Option Nat) : Nat := geconsolideerd.getD enkelvoudig

/-- Art. 2:107a lid 1: goedkeuring van de algemene vergadering is nodig. `activa`: zie `art2_107a_activa`. -/
@[artikel "2:107a" 1]
def Identiteitsbesluit.goedkeuringNodig (activa : Nat) : Identiteitsbesluit → Bool
  | .overdrachtOnderneming g d => g && d
  | .samenwerking duurzaam i => duurzaam && i
  | .deelneming w eigen => eigen && decide (activa ≤ 3 * w)
  | .anders b => b

/-- Art. 2:107a lid 1 en 2: het besluit is intern in orde, en de vennootschap is naar buiten gebonden. -/
@[artikel "2:107a" 1, artikel "2:107a" 2]
def Identiteitsbesluit.gevolg (b : Identiteitsbesluit) (activa : Nat) (goedgekeurd bestuurVertegenwoordigt : Bool) : Bool × Bool := zonderGoedkeuring (b.goedkeuringNodig activa) goedgekeurd bestuurVertegenwoordigt

/-- **Een overname van een derde van de activa moet langs de aandeelhouders, bij een structuurvennootschap al vanaf een kwart van het vermogen langs de commissarissen.** Zonder goedkeuring is de nv wel gebonden aan wat het bestuur tekende. -/
theorem art2_107a_overname (k : Nat) : (Identiteitsbesluit.deelneming k).goedkeuringNodig (3 * k) = true ∧ (Identiteitsbesluit.deelneming k).goedkeuringNodig (3 * k + 1) = false ∧
    (Structuurbesluit.deelneming k).goedkeuringNodig true (4 * k) = true ∧ (Identiteitsbesluit.overdrachtOnderneming true true).gevolg k false true = (false, true) ∧ (Identiteitsbesluit.overdrachtOnderneming true false).goedkeuringNodig k = false ∧
    (Identiteitsbesluit.overdrachtOnderneming false true).goedkeuringNodig k = false ∧ (Identiteitsbesluit.samenwerking true false).gevolg k false true = (true, true) ∧ (Identiteitsbesluit.samenwerking true true).goedkeuringNodig k = true ∧
    (Identiteitsbesluit.anders true).goedkeuringNodig k = true := by
  simp [Identiteitsbesluit.goedkeuringNodig, Structuurbesluit.goedkeuringNodig, Identiteitsbesluit.gevolg, zonderGoedkeuring]

/-- **Voor een concern telt de geconsolideerde balans.** Een overname van 100 is veel voor een moeder met 300 aan activa, maar niet voor een
groep met 900. Een aankoop door een ander dan de nv of haar dochter telt niet, en eenmalige samenwerking ook niet. -/
theorem art2_107a_concern : let b := Identiteitsbesluit.deelneming 100
    b.goedkeuringNodig (art2_107a_activa 300 none) = true ∧ b.goedkeuringNodig (art2_107a_activa 300 (some 900)) = false ∧
    (Identiteitsbesluit.deelneming 100 false).goedkeuringNodig 300 = false ∧
    (Identiteitsbesluit.samenwerking false true).goedkeuringNodig 300 = false := by decide

/-! ## Wanneer moet er een vergadering zijn (art. 2:108 en 2:108a) -/

/-- Art. 2:108: de laatste dag voor de jaarvergadering: "binnen zes maanden na afloop van het boekjaar", of eerder volgens de statuten. -/
@[artikel "2:108" 2]
def art2_108_uiterlijk (eindeBoekjaar : Dag) (statutenMaanden : Option Nat) : Dag := maandenNaAfloop eindeBoekjaar (min 6 (statutenMaanden.getD 6))

/-- Art. 2:108 lid 1 en 2: "Jaarlijks wordt ten minste één algemene vergadering gehouden": na dit boekjaar is de jaarvergadering op tijd gehouden. -/
@[artikel "2:108" 1, artikel "2:108" 2]
def art2_108_gehouden (eindeBoekjaar : Dag) (statutenMaanden : Option Nat) (vergaderingen : List Dag) : Bool :=
  vergaderingen.any fun d => decide (eindeBoekjaar < d ∧ d ≤ art2_108_uiterlijk eindeBoekjaar statutenMaanden)

/-- **Een vergadering in december telt niet als jaarvergadering over dat jaar**, en een op 1 juli is te laat. -/
theorem art2_108_ieder_jaar : let e := Datum.nr ⟨2025, 12, 31⟩
    art2_108_gehouden e none [] = false ∧ art2_108_gehouden e none [Datum.nr ⟨2025, 12, 31⟩, Datum.nr ⟨2026, 7, 1⟩] = false ∧
    art2_108_gehouden e none [Datum.nr ⟨2026, 6, 30⟩] = true ∧ art2_108_gehouden e (some 5) [Datum.nr ⟨2026, 6, 30⟩] = false := by decide +kernel

/-- Art. 2:108a: het eigen vermogen is gedaald tot de helft of minder van het gestorte en opgevraagde kapitaal. -/
@[artikel "2:108a"]
def Vermogensstand.halfVerloren (v : Vermogensstand) : Bool := decide (2 * v.eigenVermogen ≤ (v.gestortEnOpgevraagd : Int))

/-- Art. 2:108a: de crisisvergadering is op tijd: binnen drie maanden nadat dit voor het bestuur aannemelijk is, "ter bespreking van zo
nodig te nemen maatregelen" (`overMaatregelen`). Een vergadering over iets anders telt niet. -/
@[artikel "2:108a"]
def art2_108a_voldaan (v : Vermogensstand) (aannemelijkOp : Dag) (vergadering : Option Dag) (overMaatregelen : Bool) : Bool :=
  !v.halfVerloren || (overMaatregelen && binnenTermijn aannemelijkOp (.maanden 3) vergadering)

/-- **Is de helft van het kapitaal weg, dan moeten de aandeelhouders binnen drie maanden bij elkaar komen.** De jaarvergadering kan niet later dan 30 juni, ook niet als de jaarrekening uitstel kreeg tot oktober. -/
theorem art2_108a_crisis : let d := Datum.nr ⟨2026, 9, 1⟩; let e := art2_10a_eindeBoekjaar 2025 none
    art2_108a_voldaan ⟨250, 500, 0⟩ d none true = false ∧ art2_108a_voldaan ⟨251, 500, 0⟩ d none false = true ∧ art2_108a_voldaan ⟨-10, 500, 0⟩ d (some (Datum.nr ⟨2026, 12, 1⟩)) true = true ∧ art2_108a_voldaan ⟨-10, 500, 0⟩ d (some (Datum.nr ⟨2026, 12, 1⟩)) false = false ∧ art2_108a_voldaan ⟨250, 500, 0⟩ d (some (Datum.nr ⟨2026, 12, 2⟩)) true = false ∧
    art2_108_uiterlijk e none = Datum.nr ⟨2026, 6, 30⟩ ∧ art2_108_uiterlijk e (some 5) = Datum.nr ⟨2026, 5, 31⟩ ∧ art2_108_uiterlijk e (some 9) = Datum.nr ⟨2026, 6, 30⟩ ∧ art2_108_uiterlijk e none < art2_101_opmaakUiterlijk e .geen false 5 true := by
  decide +kernel

/-! ## Bijeenroepen, zelf of met een machtiging (art. 2:109–2:112) -/

/-- Art. 2:109: dit orgaan of deze persoon mag een vergadering bijeenroepen. -/
@[artikel "2:109"]
def art2_109_magBijeenroepen (o : Vennootschapsorgaan) (statutenGevenBevoegdheid : Bool) : Bool := o == .bestuur || o == .raadVanCommissarissen || statutenGevenBevoegdheid

/-- Hoe een verzoek of stem is gedaan. -/
@[artikel "2:110" 1, artikel "2:110" 3, artikel "2:114a" 1, artikel "2:114a" 3, artikel "2:128" 1, artikel "2:128" 2]
inductive Schriftvorm where
  | papier | elektronisch | mondeling
  deriving DecidableEq, Repr

/-- Art. 2:110 lid 3, 2:114a lid 3 en 2:128 lid 2: schriftelijk; elektronisch is ook goed, "tenzij de statuten anders bepalen". -/
@[artikel "2:110" 3, artikel "2:114a" 3, artikel "2:128" 1, artikel "2:128" 2, artikel "2:220" 3, artikel "2:224a" 3]
def Schriftvorm.voldoet (v : Schriftvorm) (statutenWeigerenElektronisch : Bool) : Bool :=
  v == .papier || (v == .elektronisch && !statutenWeigerenElektronisch)

/-- Hoeveel dagen voor de vergadering de oproeping er gewoonlijk ten minste is: vijftien (art. 2:115 lid 1), bij een beursvennootschap 42 (lid 2). -/
@[artikel "2:115" 1, artikel "2:115" 2]
def gewoneOproepdagen (n : Notering) : Nat := if n.beurs then 42 else 15

/-- Aandeelhouders of certificaathouders die een vergadering willen. -/
@[artikel "2:110" 1, artikel "2:110" 2, artikel "2:110" 3, artikel "2:111" 1]
structure Vergaderverzoek where
  /-- Het kapitaal dat zij samen vertegenwoordigen, certificaten meegeteld. -/
  kapitaal : Nat
  geplaatst : Nat
  /-- Een lagere drempel uit de statuten, als bedrag. -/
  statutenDrempel : Option Nat := none
  /-- De dag van het verzoek. -/
  verzochtOp : Option Dag
  /-- Gericht "aan het bestuur en aan de raad van commissarissen" (als die er is). -/
  aanBestuurEnRaad : Bool := true
  /-- "onder nauwkeurige opgave van de te behandelen onderwerpen". -/
  nauwkeurigeOpgave : Bool := true
  vorm : Schriftvorm := .papier
  statutenWeigerenElektronisch : Bool := false
  /-- De dag waarop de vergadering volgens de genomen maatregelen wordt gehouden. -/
  vergaderingOp : Option Dag := none
  notering : Notering := .geen
  /-- Zij hebben een redelijk belang (art. 2:111 lid 1). -/
  redelijkBelang : Bool := true
  /-- De vennootschap is verhoord of opgeroepen (art. 2:111 lid 1). -/
  gehoord : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:110 lid 1: de houders vertegenwoordigen genoeg: een tiende van het geplaatste kapitaal, of de lagere drempel uit de statuten. -/
@[artikel "2:110" 1, artikel "2:110" 2]
def Vergaderverzoek.genoeg (v : Vergaderverzoek) : Bool := decide (v.geplaatst ≤ 10 * v.kapitaal) || v.statutenDrempel.any fun d => decide (d ≤ v.kapitaal)

/-- Art. 2:110 lid 1 en 3: het verzoek aan bestuur en raad is goed gedaan: aan beide, schriftelijk en met de onderwerpen. -/
@[artikel "2:110" 1, artikel "2:110" 3, artikel "2:220" 1, artikel "2:220" 3]
def Vergaderverzoek.goedGedaan (v : Vergaderverzoek) : Bool :=
  v.verzochtOp.isSome && v.aanBestuurEnRaad && v.nauwkeurigeOpgave && v.vorm.voldoet v.statutenWeigerenElektronisch

/-- Art. 2:110 lid 1: op deze dag staat vast dat "noch het bestuur noch de raad van commissarissen … de nodige maatregelen hebben getroffen,
opdat de algemene vergadering binnen zes weken na het verzoek kon worden gehouden": de vergadering is later gepland, of zij is niet gepland en
wie nu nog oproept (`oproepdagen` vooraf), is te laat. Tot die dag kan het bestuur de maatregelen nog nemen (lezing). -/
@[artikel "2:110" 1, artikel "2:220" 1]
def Vergaderverzoek.blijftUit (v : Vergaderverzoek) (weken oproepdagen : Nat) (op : Dag) : Bool :=
  v.verzochtOp.any fun d => decide (d ≤ op) && !binnenTermijn d (.weken weken) (some (v.vergaderingOp.getD (op + oproepdagen)))

/-- Art. 2:111 lid 1: de rechter beslist "na verhoor of oproeping" van de vennootschap, en de verzoekers hebben "een redelijk belang … bij het
houden van de vergadering". Via art. 2:112 geldt dit ook als een verplichte vergadering uitblijft. -/
@[artikel "2:111" 1, artikel "2:112", artikel "2:221" 1, artikel "2:222"]
def art2_111_lid1_kanVerlenen (gehoord redelijkBelang : Bool) : Bool := gehoord && redelijkBelang

/-- Art. 2:110 lid 1 en 3 en 2:111 lid 1: de voorzieningenrechter verleent op deze dag de machtiging: genoeg kapitaal, een goed verzoek, en
geen vergadering binnen zes weken (acht bij een beursvennootschap). -/
@[artikel "2:110" 1, artikel "2:110" 3, artikel "2:111" 1]
def Vergaderverzoek.machtiging (v : Vergaderverzoek) (op : Dag) : Bool :=
  v.genoeg && v.goedGedaan && art2_111_lid1_kanVerlenen v.gehoord v.redelijkBelang &&
    v.blijftUit (if v.notering.beurs then 8 else 6) (gewoneOproepdagen v.notering) op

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

/-- Art. 2:112 en 2:111 lid 1: "iedere aandeelhouder" of certificaathouder, hoe klein ook, wordt gemachtigd als een verplichte vergadering uitblijft.
Art. 2:111 is van overeenkomstige toepassing: hij heeft een redelijk belang en de vennootschap is gehoord of opgeroepen. `houder`: hij is zo'n houder
(bij een bv: een vergadergerechtigde, art. 2:222); `uiterlijk`: de laatste dag volgens art. 2:108, 2:108a of de statuten. -/
@[artikel "2:112"]
def art2_112_machtiging (uiterlijk vandaag : Dag) (gehouden houder redelijkBelang gehoord : Bool) : Bool :=
  decide (uiterlijk < vandaag) && !gehouden && houder && art2_111_lid1_kanVerlenen gehoord redelijkBelang

/-- **Wie een tiende heeft, kan via de rechter een vergadering afdwingen zodra het binnen zes weken niet meer lukt.** Blijft de verplichte jaarvergadering uit, dan kan zelfs iemand met één aandeel dat. -/
theorem art2_110_tiende : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Vergaderverzoek := { kapitaal := 10, geplaatst := 100, verzochtOp := some d }
    v.machtiging (d + 42) = true ∧ ({ v with kapitaal := 9 } : Vergaderverzoek).machtiging (d + 42) = false ∧ ({ v with kapitaal := 5, statutenDrempel := some 5 } : Vergaderverzoek).machtiging (d + 42) = true ∧ ({ v with kapitaal := 4, statutenDrempel := some 5 } : Vergaderverzoek).machtiging (d + 42) = false ∧
    ({ v with vergaderingOp := some (d + 42) } : Vergaderverzoek).machtiging (d + 42) = false ∧ ({ v with vergaderingOp := some (d + 43) } : Vergaderverzoek).machtiging (d + 42) = true ∧
    ({ v with vergaderingOp := some (d + 56), notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging (d + 42) = false ∧ ({ v with vergaderingOp := some (d + 57), notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging (d + 42) = true ∧
    ({ v with vergaderingOp := some (d + 56), notering := .multilateraleHandelsfaciliteit } : Vergaderverzoek).machtiging (d + 42) = true ∧ ({ v with redelijkBelang := false } : Vergaderverzoek).machtiging (d + 42) = false ∧ ({ v with verzochtOp := none } : Vergaderverzoek).machtiging (d + 42) = false ∧
    ({ v with vorm := .elektronisch } : Vergaderverzoek).machtiging (d + 42) = true ∧ ({ v with vorm := .elektronisch, statutenWeigerenElektronisch := true } : Vergaderverzoek).machtiging (d + 42) = false ∧ ({ v with statutenWeigerenElektronisch := true } : Vergaderverzoek).machtiging (d + 42) = true ∧
    art2_112_machtiging d (d + 1) false true true true = true ∧ art2_112_machtiging d d false true true true = false ∧ art2_112_machtiging d (d + 1) true true true true = false := by decide +kernel

/-- **Het bestuur krijgt de tijd om zelf op te roepen, maar niet langer dan nodig.** Na 27 dagen past een oproeping van vijftien dagen nog net binnen
de zes weken, een dag later niet meer; bij een beursvennootschap is dat al na veertien dagen. Een telefoontje, een verzoek zonder onderwerpen of alleen
aan het bestuur is geen goed verzoek. Ook voor een uitgebleven jaarvergadering vraagt de rechter een redelijk belang. -/
theorem art2_110_wachten : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Vergaderverzoek := { kapitaal := 10, geplaatst := 100, verzochtOp := some d }
    v.machtiging (d + 27) = false ∧ v.machtiging (d + 28) = true ∧ v.machtiging (d - 1) = false ∧
    ({ v with vergaderingOp := some (d + 43) } : Vergaderverzoek).machtiging d = true ∧ ({ v with verzochtOp := none } : Vergaderverzoek).blijftUit 6 15 (d + 42) = false ∧
    ({ v with notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging (d + 14) = false ∧
    ({ v with notering := .gereglementeerdeMarkt } : Vergaderverzoek).machtiging (d + 15) = true ∧
    ({ v with vorm := .mondeling } : Vergaderverzoek).machtiging (d + 42) = false ∧
    ({ v with nauwkeurigeOpgave := false } : Vergaderverzoek).machtiging (d + 42) = false ∧
    ({ v with aanBestuurEnRaad := false } : Vergaderverzoek).machtiging (d + 42) = false ∧
    ({ v with gehoord := false } : Vergaderverzoek).machtiging (d + 42) = false ∧
    art2_112_machtiging d (d + 1) false false true true = false ∧ art2_112_machtiging d (d + 1) false true false true = false ∧
    art2_112_machtiging d (d + 1) false true true false = false := by decide +kernel

/-- **De oproeping op machtiging van de rechter is geldig, ook als de rechter zich vergiste** (voor het besluit: `art2_111_besluitBlijft`). Een gewone aandeelhouder mag zonder rechter alleen bijeenroepen als de statuten dat zeggen. -/
theorem art2_111_vergissing (t : Bool) : art2_111_lid2_geldig true t = true ∧ art2_111_lid2_geldig false t = false ∧ art2_111_lid3_open .hogerBeroep = false ∧ art2_111_lid3_open .cassatie = false ∧ art2_111_lid3_open .cassatieInHetBelangDerWet = true ∧
    art2_109_magBijeenroepen .bestuur false = true ∧ art2_109_magBijeenroepen .raadVanCommissarissen false = true ∧ art2_109_magBijeenroepen .buitenstaander false = false ∧ art2_109_magBijeenroepen .buitenstaander true = true := by cases t <;> decide

/-! ## De oproeping (art. 2:113–2:115) -/

/-- Hoe iemand voor de vergadering is opgeroepen. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5]
inductive Oproepmiddel where
  | landelijkDagblad
  /-- Brief aan het adres in het register. -/
  | brief
  /-- E-mail. `zijnAdres`: het is "het adres van de houder". Of hij ermee instemde en het adres zelf "voor dit doel aan de vennootschap" opgaf, telt alleen nog bij een oproeping volgens het recht van vóór
  2027 (`Boek2/Vergadering2026.lean`). -/
  | email (stemdeIn leesbaarEnReproduceerbaar opgegevenAdres : Bool) (zijnAdres : Bool := true)
  /-- Een aankondiging op internet, tot de vergadering rechtstreeks en permanent toegankelijk. -/
  | website
  deriving DecidableEq, Repr

/-- Wie wordt opgeroepen, en wat de statuten over de wijze bepalen. -/
@[artikel "2:113" 1, artikel "2:113" 3, artikel "2:113" 4]
structure Opgeroepene where
  /-- Houder van aandelen op naam; anders van aandelen aan toonder. -/
  opNaam : Bool
  /-- Houder van een certificaat. -/
  certificaathouder : Bool := false
  /-- Dat certificaat is met medewerking van de vennootschap uitgegeven. -/
  metMedewerking : Bool := true
  /-- Lid 3: de statuten bepalen dat houders van aandelen op naam per brief worden opgeroepen. -/
  statutenBrief : Bool := false
  /-- Alleen voor het recht van vóór 2027 (lid 5 oud): de statuten bepalen dat houders van toonderaandelen en certificaten via een aankondiging op internet worden opgeroepen. -/
  statutenWebsite : Bool := false
  statutenGeenEmail : Bool := false
  notering : Notering := .geen
  /-- De vorm die de voorzieningenrechter vaststelde bij zijn machtiging (art. 2:111 lid 1). -/
  vormRechter : Option Oproepmiddel := none
  deriving DecidableEq, Repr

/-- Art. 2:113 lid 3: hij wordt volgens de statuten per brief opgeroepen. -/
@[artikel "2:113" 3]
def Opgeroepene.perBrief (o : Opgeroepene) : Bool := o.opNaam && !o.certificaathouder && o.statutenBrief

/-- Art. 2:113 lid 2–5: op deze manier kan hij zelf worden opgeroepen. De vennootschap kiest tussen een landelijk dagblad en een aankondiging op internet; een beursvennootschap moet op internet. Bepalen de
statuten dat hij per brief wordt opgeroepen, dan zijn de krant en de website niet genoeg (lezing, bij de beurs: "onverminderd de leden 3 en 4"). Een e-mail kan zonder zijn instemming. Stelde de rechter de vorm vast (art. 2:111 lid 1), dan geldt die. Of de hele oproeping klopt, zegt `Opgeroepene.goedOpgeroepen`. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:111" 1]
def Opgeroepene.kan (o : Opgeroepene) (m : Oproepmiddel) : Bool :=
  match o.vormRechter with
  | some r => m == r
  | none => match m with
    | .landelijkDagblad => !o.notering.beurs && !o.perBrief
    | .brief => o.perBrief
    | .email _ leesbaar _ zijnAdres => leesbaar && zijnAdres && !o.statutenGeenEmail && (o.opNaam || o.certificaathouder)
    | .website => !o.perBrief

/-- Art. 2:113: met deze middelen samen is hij goed opgeroepen. Bij een beursvennootschap geschiedt de oproeping altijd ook door de elektronische aankondiging van
lid 5; een brief of e-mail komt daarnaast, niet daarvoor in de plaats. -/
@[artikel "2:113" 2, artikel "2:113" 3, artikel "2:113" 4, artikel "2:113" 5, artikel "2:111" 1]
def Opgeroepene.goedOpgeroepen (o : Opgeroepene) (middelen : List Oproepmiddel) : Bool :=
  middelen.any o.kan && (o.vormRechter.isSome || !o.notering.beurs || middelen.contains .website)

/-- Art. 2:113 lid 1: opgeroepen worden "de aandeelhouders alsmede de houders van de certificaten van aandelen, welke met medewerking van de
vennootschap zijn uitgegeven": ieder van hen, op een manier die voor hem kan. Een lege lijst: niet opgeroepen. -/
@[artikel "2:113" 1]
def art2_113_allenOpgeroepen (l : List (Opgeroepene × List Oproepmiddel)) : Bool :=
  l.all fun (o, m) => (o.certificaathouder && !o.metMedewerking) || o.goedOpgeroepen m

/-- **Wie de certificaathouders vergeet, heeft niet goed opgeroepen**, tenzij de certificaten buiten de nv om zijn uitgegeven. Beloven de statuten een
brief, dan is de krant niet genoeg. Een e-mail naar het adres van een ander telt niet; of hij het zelf opgaf, maakt niet uit. Schrijft de rechter een brief voor, dan wordt het een brief. -/
theorem art2_113_vergeten : let o : Opgeroepene := { opNaam := true }; let c : Opgeroepene := { opNaam := true, certificaathouder := true }
    art2_113_allenOpgeroepen [(o, [.landelijkDagblad]), (c, [.landelijkDagblad])] = true ∧
    art2_113_allenOpgeroepen [(o, [.landelijkDagblad]), (c, [])] = false ∧
    art2_113_allenOpgeroepen [(o, [.landelijkDagblad]), ({ c with metMedewerking := false }, [])] = true ∧
    art2_113_allenOpgeroepen [({ o with metMedewerking := false }, [])] = false ∧
    ({ o with statutenBrief := true } : Opgeroepene).kan .landelijkDagblad = false ∧
    ({ c with statutenBrief := true } : Opgeroepene).kan .landelijkDagblad = true ∧
    ({ c with statutenWebsite := true } : Opgeroepene).kan .landelijkDagblad = true ∧ o.kan (.email false true false false) = false ∧ o.kan (.email false true false) = true ∧
    ({ o with vormRechter := some .brief } : Opgeroepene).kan .brief = true ∧
    ({ o with vormRechter := some .brief } : Opgeroepene).kan .landelijkDagblad = false := by decide

/-- **Een gewone nv kiest tussen de krant en haar website, een beursfonds moet op zijn website.** Een e-mail kan ook als de houder niet instemde, tenzij de statuten het uitsluiten. De houder van aandelen aan toonder is niet per e-mail te bereiken, omdat de nv hem niet kent. -/
theorem art2_113_krant : let o : Opgeroepene := { opNaam := true }
    o.kan .landelijkDagblad = true ∧ o.kan .brief = false ∧ ({ o with statutenBrief := true } : Opgeroepene).kan .brief = true ∧ ({ o with statutenBrief := true, certificaathouder := true } : Opgeroepene).kan .brief = false ∧
    ({ opNaam := false, statutenBrief := true } : Opgeroepene).kan .brief = false ∧ o.kan (.email true true true) = true ∧ o.kan (.email false true true) = true ∧ o.kan (.email true false true) = false ∧ ({ o with statutenGeenEmail := true } : Opgeroepene).kan (.email true true true) = false ∧
    ({ opNaam := false } : Opgeroepene).kan (.email true true true) = false ∧ ({ opNaam := false, certificaathouder := true } : Opgeroepene).kan (.email true true true) = true ∧ o.kan .website = true ∧ ({ o with statutenBrief := true } : Opgeroepene).kan .website = false ∧ ({ opNaam := false } : Opgeroepene).kan .website = true ∧
    ({ o with notering := .gereglementeerdeMarkt } : Opgeroepene).kan .website = true ∧ ({ o with notering := .gereglementeerdeMarkt } : Opgeroepene).kan .landelijkDagblad = false ∧
    ({ o with notering := .multilateraleHandelsfaciliteit } : Opgeroepene).kan .landelijkDagblad = true := by decide

/-- **Een beursfonds zet zijn vergadering altijd op de website, en stuurt daarnaast de brief die zijn statuten beloven.** Alleen een brief of e-mail is niet genoeg, en
bij een beloofde brief de website alleen ook niet; een e-mail kan de brief vervangen. Buiten de beurs is één middel genoeg. -/
theorem art2_113_beursbrief : let o : Opgeroepene := { opNaam := true, notering := .gereglementeerdeMarkt }; let b : Opgeroepene := { o with statutenBrief := true }
    let mail := Oproepmiddel.email true true true
    o.goedOpgeroepen [.website] = true ∧ o.goedOpgeroepen [mail] = false ∧ o.goedOpgeroepen [.landelijkDagblad] = false ∧ b.goedOpgeroepen [.website] = false ∧
    b.goedOpgeroepen [.brief] = false ∧ b.goedOpgeroepen [.brief, .website] = true ∧ b.goedOpgeroepen [mail, .website] = true ∧
    ({ b with notering := .geen } : Opgeroepene).goedOpgeroepen [.brief] = true ∧ ({ b with vormRechter := some .brief } : Opgeroepene).goedOpgeroepen [.brief] = true ∧
    ({ o with vormRechter := some .brief } : Opgeroepene).goedOpgeroepen [.website] = false := by decide

/-- Wat de oproeping vermeldt. -/
@[artikel "2:114" 1]
inductive Oproepgegeven where
  /-- a -/ | onderwerpen
  /-- b: "de plaats of de elektronische weg en het tijdstip" -/ | plaatsEnTijd
  /-- c: deelname bij schriftelijk gevolmachtigde -/ | procedureVolmacht
  /-- c: deelname langs elektronische weg en elektronisch stemmen, als dat volgens art. 2:117a of 2:117aa kan -/ | procedureElektronisch
  /-- d: bij een beursvennootschap "de procedure voor deelname aan de algemene vergadering" -/ | procedureDeelname
  /-- d: het adres van de website. -/ | websiteadres
  deriving DecidableEq, Repr

/-- Art. 2:114 lid 1 en 4: de oproeping is volledig. Buiten de beurs mag zij voor de onderwerpen en de procedures van onderdeel c verwijzen naar het kantoor. Lezing: kan iemand zowel met een volmacht als
elektronisch meedoen, dan noemt zij beide, al staat er "of"; andere lezing: één van de twee is genoeg. -/
@[artikel "2:114" 1, artikel "2:114" 4]
def art2_114_volledig (notering : Notering) (elektronischeDeelname verwijstNaarKantoor : Bool) (vermeld : List Oproepgegeven) : Bool :=
  let opKantoor := [Oproepgegeven.onderwerpen, .procedureVolmacht] ++ if elektronischeDeelname then [.procedureElektronisch] else []
  ([Oproepgegeven.plaatsEnTijd] ++ (if verwijstNaarKantoor && !notering.beurs then [] else opKantoor) ++ if notering.beurs then [Oproepgegeven.procedureDeelname, .websiteadres] else []).all vermeld.contains

vereist WetOpHetFinancieelToezicht art "5:25ka" voor art2_114_volledig omdat "art. 2:114 lid 1 onder d: de website van de vennootschap"

/-- Art. 2:114 lid 3: een verplichte mededeling aan de vergadering is gedaan: in de oproeping, of in een stuk op kantoor waarnaar zij verwijst. -/
@[artikel "2:114" 3]
def art2_114_lid3_meegedeeld (inOproeping inStukOpKantoor oproepingNoemtStuk : Bool) : Bool := inOproeping || (inStukOpKantoor && oproepingNoemtStuk)

/-- Art. 2:115 lid 4: een besluit om een bepaling over de kortere oproeping van lid 3 in de statuten te zetten, vraagt "een meerderheid van ten minste twee
derden der uitgebrachte stemmen". -/
@[artikel "2:115" 4]
def art2_115_lid4_aangenomen (s : Stemming) : Bool := s.tweeDerden

/-- Hoe de bepaling over de kortere oproeping (art. 2:115 lid 3) in de statuten kwam. -/
@[artikel "2:115" 3, artikel "2:115" 4]
inductive Noodbepaling where
  | geen | bijOprichting
  | doorWijziging (s : Stemming)
  deriving DecidableEq, Repr

/-- Wie met nieuwe aandelen een afwikkeling wil voorkomen (art. 2:115 lid 3 en 5). -/
@[artikel "2:115" 3, artikel "2:115" 5]
inductive Noodentiteit where
  /-- Lid 3: "een entiteit als bedoeld in artikel 3A:2, onderdelen a tot en met e, van de Wet op het financieel toezicht". -/
  | entiteit3A2
  /-- Lid 5: een centrale tegenpartij (art. 1:1 van die wet). -/
  | centraleTegenpartij
  | andere
  deriving DecidableEq, Repr

/-- Een vergadering over nieuwe aandelen om een afwikkeling te voorkomen (art. 2:115 lid 3 en 5). -/
@[artikel "2:115" 3, artikel "2:115" 5]
structure Noodemissie where
  bepaling : Noodbepaling := .bijOprichting
  entiteit : Noodentiteit := .entiteit3A2
  /-- De vergadering is "voor een besluit tot uitgifte van aandelen". -/
  besluitTotUitgifte : Bool := true
  /-- De voorwaarden voor maatregelen van art. 1:75a Wft (lid 3) of van art. 18 lid 1, aanhef, van de verordening herstel en afwikkeling centrale
  tegenpartijen (lid 5) zijn vervuld. -/
  maatregelenMogelijk : Bool := true
  /-- De uitgifte is "noodzakelijk … om te voorkomen dat aan de voorwaarden voor afwikkeling … wordt voldaan". -/
  noodzakelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:115 lid 3–5: de kortere oproeping mag. -/
@[artikel "2:115" 3, artikel "2:115" 4, artikel "2:115" 5]
def Noodemissie.geldt (n : Noodemissie) : Bool :=
  (match n.bepaling with | .geen => false | .bijOprichting => true | .doorWijziging s => art2_115_lid4_aangenomen s) &&
    n.entiteit != .andere && n.besluitTotUitgifte && n.maatregelenMogelijk && n.noodzakelijk

vereist WetOpHetFinancieelToezicht art "3a:2" voor Noodemissie.geldt omdat "art. 2:115 lid 3: welke entiteiten"
vereist WetOpHetFinancieelToezicht art "3a:18" lid 1 voor Noodemissie.geldt omdat "art. 2:115 lid 3: de voorwaarden voor afwikkeling"
vereist WetOpHetFinancieelToezicht art "1:75a" voor Noodemissie.geldt omdat "art. 2:115 lid 3: de voorwaarden om maatregelen op te leggen"

/-- Hoeveel dagen voor de vergadering de oproeping er ten minste is (art. 2:115 lid 1–3 en 5): vijftien, bij een beursvennootschap 42, en tien bij een
noodemissie. -/
@[artikel "2:115" 1, artikel "2:115" 2, artikel "2:115" 3, artikel "2:115" 5]
def art2_115_oproepdagen (notering : Notering) (nood : Option Noodemissie) : Nat := if nood.any (·.geldt) then 10 else gewoneOproepdagen notering

/-- Wat de voorzieningenrechter bij zijn machtiging bepaalde, en hoe er toen is opgeroepen (art. 2:111). -/
@[artikel "2:111" 1, artikel "2:111" 2, artikel "2:221" 1, artikel "2:221" 2]
structure Oproepmachtiging where
  /-- De termijn die hij vaststelde: zoveel dagen voor de vergadering. -/
  termijn : Nat
  /-- De oproeping vermeldt "dat zij krachtens rechterlijke machtiging geschiedt". -/
  vermeld : Bool := true
  terechtVerleend : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:115 lid 1 en 2:111: de aankondiging op deze dag is op tijd: `dagen` voor de vergadering, of de termijn van de rechter, en dan met vermelding van
de machtiging. -/
@[artikel "2:115" 1, artikel "2:111" 1, artikel "2:111" 2, artikel "2:221" 1, artikel "2:221" 2]
def oproepingOpTijd (m : Option Oproepmachtiging) (dagen : Nat) (op vergadering : Dag) : Bool :=
  decide (op + (m.elim dagen (·.termijn)) ≤ vergadering) && m.all fun x => art2_111_lid2_geldig x.vermeld x.terechtVerleend

/-- Hoe een onderwerp is aangekondigd (art. 2:114 lid 2). -/
@[artikel "2:114" 2, artikel "2:224" 2]
inductive Agendering where
  | inOproeping
  /-- Later. `opDezelfdeWijze`: zoals de oproeping zelf. -/
  | later (op : Dag) (opDezelfdeWijze : Bool)
  | niet
  deriving DecidableEq, Repr

/-- Waar wordt vergaderd, als de vergadering niet alleen digitaal is. Gemeenten zijn nummers. -/
@[artikel "2:116", artikel "2:226" 1]
structure Vergaderplaats where
  gemeente : Nat
  inNederland : Bool := true
  /-- De plaatsen die de statuten noemen. -/
  volgensStatuten : List Nat := []
  /-- De gemeente waar de vennootschap haar woonplaats heeft. -/
  woonplaats : Nat
  deriving DecidableEq, Repr

/-- Art. 2:116 en 2:226 lid 1: "ter plaatse bij de statuten vermeld, of anders in de gemeente waar de naamloze vennootschap haar woonplaats heeft". -/
@[artikel "2:116", artikel "2:226" 1]
def Vergaderplaats.volgensRegel (p : Vergaderplaats) : Bool :=
  if p.volgensStatuten.isEmpty then p.gemeente == p.woonplaats else p.volgensStatuten.contains p.gemeente

/-- Art. 2:116: de algemene vergaderingen van een nv worden bovendien "in Nederland" gehouden, ook als de statuten een buitenlandse plaats noemen. -/
@[artikel "2:116"]
def Vergaderplaats.juistVoorNv (p : Vergaderplaats) : Bool := p.inNederland && p.volgensRegel

/-- Een vergadering en een besluit daarin. -/
@[artikel "2:114" 2, artikel "2:115" 1, artikel "2:115" 2, artikel "2:116"]
structure Vergaderbesluit where
  /-- De dag van de oproeping; `none`: niet opgeroepen. -/
  opgeroepen : Option Dag
  vergadering : Dag
  /-- Opgeroepen krachtens een machtiging van de voorzieningenrechter. -/
  machtiging : Option Oproepmachtiging := none
  notering : Notering := .geen
  /-- Opgeroepen onder een statutaire bepaling als bedoeld in art. 2:115 lid 3, voor dit besluit. -/
  noodemissie : Option Noodemissie := none
  onderwerp : Agendering := .inOproeping
  plaats : Vergaderplaats := { gemeente := 1, woonplaats := 1 }
  toegang : Toegangsvorm := .fysiek
  /-- Wat is geregeld over vergaderen op afstand (art. 2:117a en 2:117aa). -/
  toegangsregeling : Toegangsregeling := {}
  /-- Op de vergadering wordt "een besluit tot vaststelling van de jaarrekening" genomen (art. 2:117aa lid 2 onder a). -/
  overJaarrekening : Bool := false
  /-- De vennootschap houdt deze vergadering volgens het recht van vóór 2027 (`toegangsversie`). -/
  kiestOudRecht : Bool := false
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:116: de vergadering wordt gehouden waar dat hoort: op de juiste plaats, of zonder plaats als zij alleen digitaal mag zijn. Lezing: een digitale vergadering die niet mag, is er een "gehouden elders dan behoort". Onder het recht van
vóór 2027 mag het nooit. Bij een hybride vergadering telt hier alleen de zaal; of wie op afstand meedoet geldig stemt, zegt `Toegangsregeling.opAfstand`. -/
@[artikel "2:116", artikel "2:117a" 1, artikel "2:117aa" 2]
def Vergaderbesluit.waarHetHoort (b : Vergaderbesluit) : Bool :=
  if b.toegang == .digitaal then toegangsversie b.vergadering b.kiestOudRecht == .vanaf2027 && b.toegangsregeling.toegestaan b.notering b.overJaarrekening .digitaal else b.plaats.juistVoorNv

/-- Art. 2:114 lid 2, 2:115 en 2:116: er kan een wettig besluit worden genomen. Is er te laat of niet opgeroepen, of was het onderwerp niet aangekondigd, dan alleen met algemene stemmen van het hele kapitaal; op een verkeerde plaats is het genoeg dat
het hele kapitaal er is. Lezingen: de termijn van de rechter gaat ook bij een beursvennootschap voor, al staat "Behoudens" alleen in art. 2:115 lid 1; en de sanctie van
lid 1 geldt ook voor de 42 dagen van lid 2 en de tien van lid 3. -/
@[artikel "2:114" 2, artikel "2:115" 1, artikel "2:115" 2, artikel "2:116"]
def Vergaderbesluit.wettig (b : Vergaderbesluit) : Bool :=
  let opTijd := oproepingOpTijd b.machtiging (art2_115_oproepdagen b.notering b.noodemissie)
  let aangekondigd := match b.onderwerp with
    | .inOproeping => true
    | .later op wijze => wijze && opTijd op b.vergadering
    | .niet => false
  ((b.opgeroepen.any (opTijd · b.vergadering) && aangekondigd) || b.stemming.eenstemmigVoltallig) &&
    (b.waarHetHoort || decide (b.stemming.geplaatst ≤ b.stemming.vertegenwoordigd))

/-- **Een verrassing op de agenda kan alleen als iedereen er is en iedereen ja zegt.** Te laat oproepen heeft hetzelfde gevolg. Op Ibiza vergaderen kan als niemand ontbreekt; daar is een gewone meerderheid genoeg. -/
theorem art2_115_verrassing : let v := Datum.nr ⟨2026, 9, 30⟩
    let s : Stemming := { voor := 60, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }
    let b : Vergaderbesluit := { opgeroepen := some (v - 15), vergadering := v, stemming := s }
    b.wettig = true ∧ ({ b with opgeroepen := some (v - 14) } : Vergaderbesluit).wettig = false ∧ ({ b with opgeroepen := none } : Vergaderbesluit).wettig = false ∧ ({ b with opgeroepen := none, stemming := { s with voor := 100 } } : Vergaderbesluit).wettig = true ∧
    ({ b with opgeroepen := none, stemming := { s with voor := 100, vertegenwoordigd := 99 } } : Vergaderbesluit).wettig = false ∧ ({ b with onderwerp := .niet } : Vergaderbesluit).wettig = false ∧
    ({ b with plaats := { gemeente := 2, woonplaats := 1 } } : Vergaderbesluit).wettig = true ∧ ({ b with plaats := { gemeente := 2, woonplaats := 1 }, stemming := { s with vertegenwoordigd := 99 } } : Vergaderbesluit).wettig = false ∧
    ({ b with notering := .gereglementeerdeMarkt } : Vergaderbesluit).wettig = false ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 42) } : Vergaderbesluit).wettig = true ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 41) } : Vergaderbesluit).wettig = false ∧
    ({ b with notering := .gereglementeerdeMarkt, noodemissie := some {}, opgeroepen := some (v - 10) } : Vergaderbesluit).wettig = true ∧ ({ b with noodemissie := some {}, opgeroepen := some (v - 9) } : Vergaderbesluit).wettig = false ∧
    ({ b with machtiging := some { termijn := 5 }, opgeroepen := some (v - 5) } : Vergaderbesluit).wettig = true ∧ art2_115_lid4_aangenomen s = false := by decide +kernel

/-- **Een nv die alleen online vergadert, hoeft geen zaal in Nederland te hebben, maar haar statuten moeten het toelaten, of er moet nood zijn.** Anders kan zij alleen besluiten als het hele kapitaal er is. In
2026 kon het nog niet, en ook niet als zij in 2027 voor het oude recht kiest. Een hybride vergadering heeft wel een zaal, op de goede plaats. -/
theorem art2_116_digitaal : let v := Datum.nr ⟨2027, 5, 28⟩; let d : Toegangsregeling := { statuten := [.hybride, .digitaal] }
    let b : Vergaderbesluit := { opgeroepen := some (v - 50), vergadering := v, plaats := { gemeente := 9, inNederland := false, woonplaats := 1 }, stemming := { voor := 60, uitgebracht := 90, vertegenwoordigd := 90, geplaatst := 100 } }
    b.wettig = false ∧ ({ b with toegang := .digitaal } : Vergaderbesluit).wettig = false ∧ ({ b with toegang := .digitaal, toegangsregeling := d } : Vergaderbesluit).wettig = true ∧
    ({ b with toegang := .hybride, toegangsregeling := d } : Vergaderbesluit).wettig = false ∧ ({ b with toegang := .digitaal, stemming := { b.stemming with vertegenwoordigd := 100 } } : Vergaderbesluit).wettig = true ∧
    ({ b with toegang := .digitaal, toegangsregeling := d, overJaarrekening := true } : Vergaderbesluit).wettig = true ∧
    ({ b with toegang := .digitaal, toegangsregeling := d, kiestOudRecht := true } : Vergaderbesluit).wettig = false ∧ ({ b with toegang := .digitaal, toegangsregeling := d, opgeroepen := some (Datum.nr ⟨2026, 11, 1⟩), vergadering := Datum.nr ⟨2026, 12, 31⟩ } : Vergaderbesluit).wettig = false ∧
    ({ b with toegang := .digitaal, toegangsregeling := { nood := some { uitzonderlijk := true, veiligheidEnGezondheidInGevaar := true, inOproeping := true } } } : Vergaderbesluit).wettig = true ∧
    ({ b with toegang := .digitaal, toegangsregeling := { d with omstandigheden := [{}] }, notering := .gereglementeerdeMarkt, overJaarrekening := true } : Vergaderbesluit).wettig = false ∧
    ({ b with toegang := .digitaal, toegangsregeling := { d with omstandigheden := [{}] }, notering := .gereglementeerdeMarkt } : Vergaderbesluit).wettig = true := by decide +kernel

/-- **De verkorte oproeping is alleen voor nieuwe aandelen in nood.** Een ander besluit in dezelfde haast is niet wettig, en ook niet als de entiteit, de
voorwaarden van de Wet op het financieel toezicht, de noodzaak of een deugdelijke bepaling in de statuten ontbreekt. -/
theorem art2_115_noodemissie : let g (n : Option Noodemissie) := art2_115_oproepdagen .gereglementeerdeMarkt n
    let s : Stemming := { voor := 2, uitgebracht := 3 }
    g (some {}) = 10 ∧ g none = 42 ∧ g (some { besluitTotUitgifte := false }) = 42 ∧ g (some { entiteit := .andere }) = 42 ∧
    g (some { entiteit := .centraleTegenpartij }) = 10 ∧ g (some { maatregelenMogelijk := false }) = 42 ∧ g (some { noodzakelijk := false }) = 42 ∧
    g (some { bepaling := .geen }) = 42 ∧ g (some { bepaling := .doorWijziging s }) = 10 ∧
    g (some { bepaling := .doorWijziging { s with voor := 3, uitgebracht := 5 } }) = 42 := by decide

/-- **Een besluit op een vergadering die de rechter toestond, blijft staan, ook als hij de machtiging ten onrechte gaf**, maar alleen als de oproeping de
machtiging noemt. Een onderwerp mag later worden aangekondigd, mits nog op tijd en op dezelfde wijze. Antwerpen in de statuten helpt een nv niet. -/
theorem art2_111_besluitBlijft (t : Bool) : let v := Datum.nr ⟨2026, 9, 30⟩
    let b : Vergaderbesluit := { opgeroepen := some (v - 30), vergadering := v, stemming := { voor := 60, uitgebracht := 90, vertegenwoordigd := 90, geplaatst := 100 } }
    let r (m : Oproepmachtiging) : Vergaderbesluit := { b with opgeroepen := some (v - 5), machtiging := some m }
    (r { termijn := 5, terechtVerleend := t }).wettig = true ∧ (r { termijn := 5, terechtVerleend := t, vermeld := false }).wettig = false ∧
    (r { termijn := 6, terechtVerleend := t }).wettig = false ∧
    ({ b with onderwerp := .later (v - 15) true } : Vergaderbesluit).wettig = true ∧ ({ b with onderwerp := .later (v - 14) true } : Vergaderbesluit).wettig = false ∧
    ({ b with onderwerp := .later (v - 15) false } : Vergaderbesluit).wettig = false ∧
    ({ b with plaats := { gemeente := 9, inNederland := false, volgensStatuten := [9], woonplaats := 1 } } : Vergaderbesluit).wettig = false ∧
    ({ b with plaats := { gemeente := 2, volgensStatuten := [2], woonplaats := 1 } } : Vergaderbesluit).wettig = true ∧
    ({ b with plaats := { gemeente := 1, volgensStatuten := [2], woonplaats := 1 } } : Vergaderbesluit).wettig = false := by
  cases t <;> decide +kernel

/-- **Een besluit zonder geldige oproeping is niet zomaar nietig**: het is een gebrek in de totstandkoming, dus vernietigbaar (art. 2:15). -/
theorem art2_115_vernietigbaar (b : Vergaderbesluit) (h : b.wettig = false) : Besluitgebreken.geldigheid { totstandkomingsgebrek := !b.wettig } = .vernietigbaar := by rw [h]; decide

/-- **De agenda mag buiten de beurs op kantoor liggen**, maar plaats (of elektronische weg) en tijd moeten altijd in de oproeping staan. Kun je op afstand meedoen, dan zegt sinds 2027 ook een gewone nv hoe. -/
theorem art2_114_agenda : art2_114_volledig .geen false true [.plaatsEnTijd] = true ∧ art2_114_volledig .gereglementeerdeMarkt false true [.plaatsEnTijd, .websiteadres] = false ∧ art2_114_volledig .geen false false [.plaatsEnTijd, .onderwerpen] = false ∧
    art2_114_volledig .geen false false [.plaatsEnTijd, .procedureVolmacht] = false ∧ art2_114_volledig .geen true false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht] = false ∧ art2_114_volledig .geen true false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .procedureElektronisch] = true ∧ art2_114_volledig .geen true true [.plaatsEnTijd] = true ∧ art2_114_volledig .geen false true [.onderwerpen, .procedureVolmacht] = false ∧
    art2_114_volledig .gereglementeerdeMarkt false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .procedureDeelname, .websiteadres] = true ∧ art2_114_volledig .gereglementeerdeMarkt true false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .procedureDeelname, .websiteadres] = false ∧
    art2_114_volledig .gereglementeerdeMarkt false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .websiteadres] = false ∧
    art2_114_volledig .gereglementeerdeMarkt false false [.plaatsEnTijd, .onderwerpen, .procedureVolmacht, .procedureDeelname] = false ∧ art2_114_lid3_meegedeeld false true false = false ∧ art2_114_lid3_meegedeeld false true true = true ∧ art2_114_lid3_meegedeeld true false false = true ∧
    art2_114_lid3_meegedeeld false false true = false := by decide

/-! ## Een onderwerp op de agenda zetten (art. 2:114a) -/

/-- Een verzoek om een onderwerp te behandelen. -/
@[artikel "2:114a" 1, artikel "2:114a" 2, artikel "2:114a" 3]
structure Agendaverzoek where
  /-- Het kapitaal van de aandelen van de verzoekers. -/
  kapitaal : Nat
  /-- Lid 2: het kapitaal achter hun certificaten die met medewerking van de vennootschap zijn uitgegeven; bij een bv achter ander vergaderrecht. -/
  viaCertificaten : Nat := 0
  geplaatst : Nat
  ontvangen : Dag
  /-- Met redenen, of met een voorstel voor een besluit. -/
  metRedenenOfVoorstel : Bool := true
  /-- Een lager deel van het kapitaal volgens de statuten: een op zoveel. -/
  statutenNoemer : Option Nat := none
  /-- Een kortere indieningstermijn volgens de statuten, in dagen. -/
  statutenDagen : Option Nat := none
  vorm : Schriftvorm := .papier
  statutenWeigerenElektronisch : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:114a lid 1: hun deel van het kapitaal is genoeg: drie honderdste, of minder volgens de statuten. -/
@[artikel "2:114a" 1, artikel "2:114a" 2]
def Agendaverzoek.genoeg (a : Agendaverzoek) : Bool :=
  let k := a.kapitaal + a.viaCertificaten
  decide (3 * a.geplaatst ≤ 100 * k) || a.statutenNoemer.any fun n => decide (a.geplaatst ≤ n * k)

/-- Art. 2:114a: het onderwerp moet in de oproeping: het verzoek kwam uiterlijk op de zestigste dag voor de vergadering binnen. -/
@[artikel "2:114a" 1, artikel "2:114a" 2, artikel "2:114a" 3]
def Agendaverzoek.moetOpAgenda (a : Agendaverzoek) (vergadering : Dag) : Bool :=
  a.genoeg && a.metRedenenOfVoorstel && a.vorm.voldoet a.statutenWeigerenElektronisch && decide (a.ontvangen + min 60 (a.statutenDagen.getD 60) ≤ vergadering)

/-- **Drie procent is genoeg voor de agenda, tien procent voor een eigen vergadering.** Wie op dag 59 komt, moet wachten tot de volgende keer. -/
theorem art2_114a_drieProcent : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Agendaverzoek := { kapitaal := 3, geplaatst := 100, ontvangen := v - 60 }
    a.moetOpAgenda v = true ∧ ({ a with kapitaal := 2 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with ontvangen := v - 59 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with kapitaal := 1, statutenNoemer := some 100 } : Agendaverzoek).moetOpAgenda v = true ∧
    ({ a with kapitaal := 1, statutenNoemer := some 99 } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with ontvangen := v - 30, statutenDagen := some 30 } : Agendaverzoek).moetOpAgenda v = true ∧ ({ a with ontvangen := v - 60, statutenDagen := some 90 } : Agendaverzoek).moetOpAgenda v = true ∧
    ({ a with metRedenenOfVoorstel := false } : Agendaverzoek).moetOpAgenda v = false ∧ ({ a with vorm := .mondeling } : Agendaverzoek).moetOpAgenda v = false ∧
    ({ a with vorm := .elektronisch } : Agendaverzoek).moetOpAgenda v = true ∧ ({ a with vorm := .elektronisch, statutenWeigerenElektronisch := true } : Agendaverzoek).moetOpAgenda v = false ∧
    ({ a with kapitaal := 1, viaCertificaten := 2 } : Agendaverzoek).moetOpAgenda v = true ∧
    Vergaderverzoek.genoeg { kapitaal := 3, geplaatst := 100, verzochtOp := none } = false := by decide +kernel

/-! ## De bedenktijd (art. 2:114b) -/

/-- Langs welke weg houders om behandeling van een voorstel vragen (art. 2:114b lid 2 onder a). -/
@[artikel "2:114b" 2]
inductive Bedenkverzoek where
  /-- "overeenkomstig artikel 114a", voor een vergadering op deze dag. -/
  | agenda (a : Agendaverzoek) (vergadering : Dag)
  /-- "op de voet van artikel 110 lid 1". -/
  | eigenVergadering (v : Vergaderverzoek)
  /-- "overeenkomstig de statuten van de vennootschap"; `voldaan`: aan wat die vragen. -/
  | volgensStatuten (voldaan : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 2 onder a: het verzoek is langs een van de drie wegen gedaan. -/
@[artikel "2:114b" 2]
def Bedenkverzoek.telt : Bedenkverzoek → Bool
  | .agenda a v => a.moetOpAgenda v
  | .eigenVergadering v => v.genoeg && v.goedGedaan
  | .volgensStatuten voldaan => voldaan

/-- Waarom het bestuur bedenktijd neemt. -/
@[artikel "2:114b" 2]
inductive Bedenkgrond where
  /-- a: houders vragen om bestuurders of commissarissen te benoemen, schorsen of ontslaan, of de statuten daarover te wijzigen. -/
  | personeelsvoorstel (verzoek : Bedenkverzoek)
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
  b.notering.ruim && !b.gebruikt359b && (match b.grond with | .personeelsvoorstel v => v.telt | .openbaarBod o => !o | .anders => false) && b.wezenlijkInStrijd && b.gemotiveerd && b.raadKeurtGoed.getD true

/-- Art. 2:114b lid 5, laatste zin: na bedenktijd op de ene grond van lid 2 blijft bedenktijd "op een andere grond" mogelijk. Over een tweede keer op dezelfde
grond zegt het lid niets. -/
@[artikel "2:114b" 5]
def Bedenkgrond.onverletNa (nieuw eerder : Bedenkgrond) : Bool := match nieuw, eerder with
  | .personeelsvoorstel _, .openbaarBod _ | .openbaarBod _, .personeelsvoorstel _ => true
  | _, _ => false

/-- Vanaf wanneer de bedenktijd wordt gerekend. -/
@[artikel "2:114b" 5]
inductive Bedenkbegin where
  /-- De laatste dag waarop een agendaverzoek voor de eerstvolgende vergadering binnen moest zijn. -/
  | uiterlijkeIndiening (op : Dag)
  /-- Bij een bod. `gekozen`: de dag die het bestuur als begin koos; `uitgebracht`: de dag waarop het bod is uitgebracht, `none` als het nog alleen is
  aangekondigd. -/
  | bod (gekozen uitgebracht : Option Dag)
  /-- De dag waarop de voorzieningenrechter houders machtigde (art. 2:111). -/
  | machtigingVerleend (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 5: de eerste dag van de bedenktijd. Bij een bod wordt gerekend "vanaf uiterlijk de dag na de dag waarop het openbaar bod is uitgebracht":
eerder beginnen mag. `none`: het bod is alleen aangekondigd en het bestuur koos geen begin, dus de termijn loopt nog niet. -/
@[artikel "2:114b" 5]
def Bedenkbegin.eersteDag : Bedenkbegin → Option Dag
  | .uiterlijkeIndiening d => some (d + 1)
  | .machtigingVerleend d => some d
  | .bod gekozen uitgebracht => match gekozen, uitgebracht with
    | some g, some u => some (min g (u + 1))
    | g, u => g <|> u.map (· + 1)

/-- Wie de bedenktijd eerder beëindigt (art. 2:114b lid 4 en 5). -/
@[artikel "2:114b" 4, artikel "2:114b" 5]
inductive Bedenktijdstop where
  /-- Lid 5: het bestuur, met de goedkeuring van lid 3; `raadKeurtGoed` als bij `Bedenktijdbesluit`. -/
  | bestuur (op : Dag) (gemotiveerd : Bool) (raadKeurtGoed : Option Bool)
  /-- Lid 4: de ondernemingskamer. -/
  | ondernemingskamer (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 5: op deze dag eindigt de bedenktijd eerder. Voor het besluit van het bestuur is "Lid 3 … van overeenkomstige toepassing": met redenen omkleed en
goedgekeurd door de raad van commissarissen, als die er is. -/
@[artikel "2:114b" 3, artikel "2:114b" 5]
def Bedenktijdstop.werktOp : Bedenktijdstop → Option Dag
  | .bestuur op gemotiveerd raad => if gemotiveerd && raad.getD true then some op else none
  | .ondernemingskamer op => some op

/-- Art. 2:114b lid 5: de laatste dag: hooguit 250 dagen, eerder als het bestuur of de ondernemingskamer dat beslist, en uiterlijk op de dag na de gestanddoening van een bod.
`none`: de termijn loopt nog niet. -/
@[artikel "2:114b" 5]
def Bedenkbegin.laatsteDag (b : Bedenkbegin) (dagen : Nat) (stop : Option Bedenktijdstop) (gestandGedaan : Option Dag) : Option Dag :=
  b.eersteDag.map fun eerste =>
    let vol := eerste + (min dagen 250 - 1)
    min vol (min ((stop.bind (·.werktOp)).getD vol) (gestandGedaan.elim vol (· + 1)))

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

/-- Art. 2:114b lid 6: de bevoegdheid is tijdens de bedenktijd opgeschort, "tenzij de vennootschap het voorstel tot benoeming, schorsing of ontslag van een bestuurder of
commissaris … als punt ter stemming vermeldt". Die uitzondering noemt een statutenwijziging en het opzeggen van het vertrouwen (art. 2:161a) niet; die blijven opgeschort.
Andere lezing: opzeggen van het vertrouwen is een voorstel tot ontslag. -/
@[artikel "2:114b" 6]
def Vergaderbevoegdheid.opgeschort (v : Vergaderbevoegdheid) (inBedenktijd doorVennootschapTerStemming : Bool) : Bool :=
  inBedenktijd && match v with
    | .statutenWijzigen p => p
    | .benoemenSchorsenOntslaan => !doorVennootschapTerStemming
    | .vertrouwenOpzeggen => true
    | .andere => false

/-- Waarom de ondernemingskamer de bedenktijd beëindigt (art. 2:114b lid 4). -/
@[artikel "2:114b" 4]
inductive Bedenktijdeinde where
  /-- a: het bestuur kon in redelijkheid niet tot zijn oordeel komen. -/ | oordeelOnredelijk
  /-- b: voortduren draagt redelijkerwijs niet meer bij aan een zorgvuldig beleid. -/ | nietLangerNuttig
  /-- c: een maatregel die "naar aard, doel en strekking met de bedenktijd" overeenkomt, is actief. `verzocht`: deze houders vroegen schriftelijk om te stoppen;
  `tijdigGestopt`: hij is binnen redelijke termijn beëindigd of opgeschort. -/ | andereMaatregel (verzocht tijdigGestopt : Bool)
  /-- De houders zijn het er niet mee eens. -/ | nietEens
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 4: de ondernemingskamer moet het verzoek toewijzen. De verzoekers konden bij het inroepen een onderwerp op de agenda zetten (art. 2:114a); certificaathouders
tellen als aandeelhouders (lid 10). -/
@[artikel "2:114b" 4, artikel "2:114b" 10]
def Bedenktijdeinde.toewijzen (g : Bedenktijdeinde) (verzoekers : Agendaverzoek) : Bool :=
  verzoekers.genoeg && match g with
    | .oordeelOnredelijk | .nietLangerNuttig => true
    | .andereMaatregel verzocht gestopt => verzocht && !gestopt
    | .nietEens => false

/-- Een standpunt dat geraadpleegde houders of de ondernemingsraad aan het bestuur kenbaar maakten (art. 2:114b lid 7). -/
@[artikel "2:114b" 7]
structure Bedenkstandpunt where
  /-- Zij stemden in met plaatsing. -/
  instemming : Bool := true
  /-- Het bestuur plaatste het "onverwijld op de website van de vennootschap". -/
  onverwijldGeplaatst : Bool
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 7–9: wat het bestuur in en na de bedenktijd deed. -/
@[artikel "2:114b" 7, artikel "2:114b" 8, artikel "2:114b" 9]
structure Bedenkbeleid where
  /-- "alle informatie die nodig is voor een zorgvuldige beleidsbepaling" is vergaard. -/
  informatieVergaard : Bool := true
  /-- De houders die bij het inroepen ten minste drie honderdste van het kapitaal vertegenwoordigden, zijn geraadpleegd. -/
  houdersGeraadpleegd : Bool := true
  /-- Welke ondernemingsraad er is; "Artikel 107a lid 4 is van overeenkomstige toepassing", dus ook die van een dochter kan tellen. -/
  raad : Raadsstandpunt := { eigenRaad := true }
  raadGeraadpleegd : Bool := true
  standpunten : List Bedenkstandpunt := []
  verslagTerInzageEnOpWebsite : Option Dag
  /-- Het verslag staat als bespreekpunt in de oproeping voor de eerstvolgende vergadering. -/
  opAgenda : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:114b lid 7–9: het bestuur voldeed; het verslag was er uiterlijk een week na de laatste dag. -/
@[artikel "2:114b" 7, artikel "2:114b" 8, artikel "2:114b" 9]
def Bedenkbeleid.voldoet (b : Bedenkbeleid) (laatsteDag : Dag) : Bool :=
  b.informatieVergaard && b.houdersGeraadpleegd && (!b.raad.teHoren || b.raadGeraadpleegd) &&
    b.standpunten.all (fun s => !s.instemming || s.onverwijldGeplaatst) && b.opAgenda && b.verslagTerInzageEnOpWebsite.any fun d => (AlgemeneTermijnenwet.einddag laatsteDag (.weken 1)).any (d ≤ ·)

/-- **Een beursbestuur dat dreigt te worden weggestuurd, kan 250 dagen op de rem trappen**, maar niet bij een bod waar het zelf mee instemde, en niet zonder zijn commissarissen. Een nv zonder notering kan het niet. -/
theorem art2_114b_rem : let v := Datum.nr ⟨2026, 9, 30⟩
    let g (k : Nat) (ontvangen : Dag) := Bedenkgrond.personeelsvoorstel (.agenda { kapitaal := k, geplaatst := 100, ontvangen := ontvangen } v)
    let b : Bedenktijdbesluit := { notering := .gereglementeerdeMarkt, grond := g 3 (v - 60) }
    b.geldig = true ∧ ({ b with grond := g 2 (v - 60) } : Bedenktijdbesluit).geldig = false ∧ ({ b with grond := g 3 (v - 59) } : Bedenktijdbesluit).geldig = false ∧ ({ b with grond := .openbaarBod false } : Bedenktijdbesluit).geldig = true ∧ ({ b with grond := .openbaarBod true } : Bedenktijdbesluit).geldig = false ∧ ({ b with grond := .anders } : Bedenktijdbesluit).geldig = false ∧ ({ b with notering := .geen } : Bedenktijdbesluit).geldig = false ∧
    ({ b with notering := .vergelijkbaarBuitenEU } : Bedenktijdbesluit).geldig = true ∧ ({ b with raadKeurtGoed := some false } : Bedenktijdbesluit).geldig = false ∧ ({ b with raadKeurtGoed := none } : Bedenktijdbesluit).geldig = true ∧
    ({ b with wezenlijkInStrijd := false } : Bedenktijdbesluit).geldig = false ∧ ({ b with gemotiveerd := false } : Bedenktijdbesluit).geldig = false ∧ ({ b with gebruikt359b := true } : Bedenktijdbesluit).geldig = false := by decide +kernel

/-- **Wie te weinig aandelen heeft voor een verzoek, kan ook geen bedenktijd uitlokken**: 9 procent niet voor een eigen vergadering. Na bedenktijd om een
bod kan er nog bedenktijd volgen om een ontslagvoorstel, en andersom. -/
theorem art2_114b_weg : let d := Datum.nr ⟨2026, 9, 1⟩; let v (k : Nat) := Bedenkverzoek.eigenVergadering { kapitaal := k, geplaatst := 100, verzochtOp := some d }
    (v 10).telt = true ∧ (v 9).telt = false ∧ (Bedenkverzoek.eigenVergadering { kapitaal := 10, geplaatst := 100, verzochtOp := none }).telt = false ∧
    (Bedenkverzoek.volgensStatuten false).telt = false ∧ (Bedenkverzoek.volgensStatuten true).telt = true ∧
    Bedenkgrond.onverletNa (.personeelsvoorstel (v 10)) (.openbaarBod false) = true ∧ Bedenkgrond.onverletNa (.openbaarBod false) (.personeelsvoorstel (v 10)) = true ∧
    Bedenkgrond.onverletNa (.openbaarBod false) (.openbaarBod false) = false := by decide +kernel

/-- **De klok begint op dag 59 voor de vergadering, zodat de vergadering zelf al in de bedenktijd valt.** Het ontslag kan dan niet, tenzij het bestuur het zelf op de agenda zet. Gewone besluiten gaan door. -/
theorem art2_114b_klok : let v := Datum.nr ⟨2026, 9, 30⟩; let begin_ := Bedenkbegin.uiterlijkeIndiening (v - 60)
    begin_.eersteDag = some (v - 59) ∧ begin_.laatsteDag 400 none none = some (v - 60 + 250) ∧ v ≤ v - 60 + 250 ∧
    begin_.laatsteDag 250 (some (.bestuur v true (some true))) none = some v ∧ begin_.laatsteDag 250 (some (.ondernemingskamer v)) none = some v ∧
    begin_.laatsteDag 250 none (some v) = some (v + 1) ∧ begin_.laatsteDag 100 none none = some (v - 60 + 100) ∧ (Bedenkbegin.machtigingVerleend v).eersteDag = some v ∧
    Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort true false = true ∧ Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort true true = false ∧ Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort false false = false ∧
    Vergaderbevoegdheid.vertrouwenOpzeggen.opgeschort true false = true ∧ (Vergaderbevoegdheid.statutenWijzigen false).opgeschort true false = false ∧ (Vergaderbevoegdheid.statutenWijzigen true).opgeschort true false = true ∧ Vergaderbevoegdheid.andere.opgeschort true false = false := by
  decide +kernel

/-- **Het bestuur kan de rem niet loslaten als de commissarissen dat weigeren.** Bij een bod begint de termijn uiterlijk op de dag nadat het is uitgebracht; het bestuur
mag eerder beginnen, en zonder uitgebracht bod en zonder gekozen begin loopt er nog niets. Zet de vennootschap een statutenwijziging of het opzeggen van het vertrouwen
zelf op de agenda, dan helpt dat niet: de uitzondering noemt alleen benoeming, schorsing en ontslag. Voor het opzeggen van het vertrouwen (art. 2:161a) is dat een lezing;
anders gelezen is ook dat een voorstel tot ontslag (zie `Vergaderbevoegdheid.opgeschort`). -/
theorem art2_114b_einde : let v := Datum.nr ⟨2026, 9, 30⟩; let vol := some (v + 249); let m := Bedenkbegin.machtigingVerleend v
    m.laatsteDag 250 none none = vol ∧ m.laatsteDag 250 (some (.bestuur (v + 9) true (some false))) none = vol ∧
    m.laatsteDag 250 (some (.bestuur (v + 9) false (some true))) none = vol ∧ m.laatsteDag 250 (some (.bestuur (v + 9) true none)) none = some (v + 9) ∧
    (Bedenkbegin.bod none (some v)).eersteDag = some (v + 1) ∧ (Bedenkbegin.bod (some (v - 20)) (some v)).eersteDag = some (v - 20) ∧
    (Bedenkbegin.bod (some (v + 20)) (some v)).eersteDag = some (v + 1) ∧ (Bedenkbegin.bod (some v) none).eersteDag = some v ∧
    (Bedenkbegin.bod none none).eersteDag = none ∧ (Bedenkbegin.bod none none).laatsteDag 250 none none = none ∧
    (Vergaderbevoegdheid.statutenWijzigen true).opgeschort true true = true ∧ Vergaderbevoegdheid.vertrouwenOpzeggen.opgeschort true true = true ∧
    (Vergaderbevoegdheid.statutenWijzigen true).opgeschort false true = false := by decide +kernel

/-- **Drie procent van de aandeelhouders kan de rem door de ondernemingskamer laten lossen, maar niet door alleen boos te zijn.** Na afloop moet het bestuur binnen een week vertellen wat het met de tijd deed. -/
theorem art2_114b_lossen : let d := Datum.nr ⟨2026, 9, 1⟩; let a (k : Nat) : Agendaverzoek := { kapitaal := k, geplaatst := 100, ontvangen := 0 }
    Bedenktijdeinde.oordeelOnredelijk.toewijzen (a 3) = true ∧ Bedenktijdeinde.oordeelOnredelijk.toewijzen (a 2) = false ∧ Bedenktijdeinde.nietEens.toewijzen (a 50) = false ∧ (Bedenktijdeinde.andereMaatregel true false).toewijzen (a 3) = true ∧
    (Bedenktijdeinde.andereMaatregel false false).toewijzen (a 3) = false ∧ (Bedenktijdeinde.andereMaatregel true true).toewijzen (a 3) = false ∧ Bedenktijdeinde.nietLangerNuttig.toewijzen (a 3) = true ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some (d + 7) } d = true ∧ Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some (d + 8) } d = false ∧ Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := none } d = false ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, houdersGeraadpleegd := false } d = false ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, informatieVergaard := false } d = false ∧
    Bedenkbeleid.voldoet { verslagTerInzageEnOpWebsite := some d, opAgenda := false } d = false := by decide +kernel

/-- **Ook de ondernemingsraad van een dochter moet worden geraadpleegd**, als de meeste werknemers in Nederland werken. Een standpunt gaat meteen op de website, tenzij
wie het gaf dat niet wil. -/
theorem art2_114b_raadplegen : let d := Datum.nr ⟨2026, 9, 1⟩; let b : Bedenkbeleid := { verslagTerInzageEnOpWebsite := some d, raadGeraadpleegd := false }
    let dochter (nl : Bool) : Raadsstandpunt := { eigenRaad := false, raadBijDochter := true, meerderheidInNederland := nl }
    b.voldoet d = false ∧ ({ b with raad := dochter true } : Bedenkbeleid).voldoet d = false ∧ ({ b with raad := dochter false } : Bedenkbeleid).voldoet d = true ∧
    ({ b with raad := { eigenRaad := false } } : Bedenkbeleid).voldoet d = true ∧
    ({ b with raadGeraadpleegd := true, standpunten := [⟨true, true⟩, ⟨false, false⟩] } : Bedenkbeleid).voldoet d = true ∧
    ({ b with raadGeraadpleegd := true, standpunten := [⟨true, true⟩, ⟨true, false⟩] } : Bedenkbeleid).voldoet d = false := by decide +kernel

/-! ## Grenzen -/

/-- **Voor een eigen vergadering is 9,9 procent te weinig, voor de agenda 2,99 procent.** -/
theorem art2_110_en_114a_grens : Vergaderverzoek.genoeg { kapitaal := 99, geplaatst := 1000, verzochtOp := none } = false ∧ Agendaverzoek.genoeg { kapitaal := 299, geplaatst := 10000, ontvangen := 0 } = false ∧ Agendaverzoek.genoeg { kapitaal := 300, geplaatst := 10000, ontvangen := 0 } = true := by decide

end Wetgeving.BurgerlijkWetboek
