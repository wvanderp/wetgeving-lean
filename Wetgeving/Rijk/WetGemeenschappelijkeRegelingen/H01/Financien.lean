import Wetgeving.Rijk.Gemeentewet.H12.Informatie
import Wetgeving.Rijk.Gemeentewet.H13.Begroting
import Wetgeving.Rijk.Provinciewet.H12.Informatie
import Wetgeving.Rijk.Provinciewet.H14.Controle
import Wetgeving.Rijk.Waterschapswet.H13.Kosten
import Wetgeving.Rijk.Waterschapswet.H15.Controle
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bevoegdheden
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht

/-!
# Wet gemeenschappelijke regelingen, art. 34–35: begroting en jaarrekening

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Dezelfde regels staan in art. 47–48 (provincies), 50f–50g (waterschappen), 58–59, 67–68, 80–81 en 90–91 (mengvormen) en 134–135 (Caribisch Nederland). Wat afwijkt, hangt hier van het hoofdstuk af.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## De weg van een begroting -/

/-- De begroting voor één jaar, van de eerste kaders tot de inzending. -/
@[artikel "34" 1, artikel "34" 2, artikel "34b", artikel "35" 1, artikel "35" 3, artikel "35" 4, artikel "47" 1, artikel "47" 2, artikel "47b", artikel "48" 1, artikel "48" 3, artikel "48" 4,
  artikel "50f" 1, artikel "50f" 2, artikel "50fa", artikel "50g" 1, artikel "50g" 3, artikel "50g" 4, artikel "58" 1, artikel "58" 2, artikel "58b", artikel "59" 1, artikel "59" 3, artikel "59" 4,
  artikel "67" 1, artikel "67" 2, artikel "67a", artikel "68" 1, artikel "68" 3, artikel "68" 4, artikel "80" 1, artikel "80" 2, artikel "80a", artikel "81" 1, artikel "81" 3, artikel "81" 4,
  artikel "90" 1, artikel "90" 2, artikel "90a", artikel "91" 1, artikel "91" 3, artikel "91" 4, artikel "134" 1, artikel "135" 1, artikel "135" 3, artikel "135" 4]
structure Begrotingsgang where
  /-- Het jaar waarvoor de begroting dient. -/
  jaar : Nat
  /-- De algemene kaders en de voorlopige jaarrekening zijn naar de raden gezonden. -/
  kaders : Option Datum
  /-- De ontwerpbegroting is naar de raden gezonden. -/
  ontwerp : Datum
  /-- Zij is aangeboden aan het algemeen bestuur; bij de andere vormen de dag van vaststelling. -/
  aangeboden : Datum
  /-- De zienswijzen van de raden zijn bij het ontwerp gevoegd. -/
  zienswijzenGevoegd : Bool := true
  /-- De raden hebben schriftelijk en met redenen gehoord wat met hun zienswijze is gedaan. -/
  antwoord : Option Datum
  vastgesteld : Datum
  ingezonden : Datum
  deriving DecidableEq, Repr

/-- Art. 34b en gelijke artikelen: de kaders en de voorlopige jaarrekening gaan "vóór 30 april" van het jaar ervoor naar de raden. In Caribisch Nederland bestaat deze stap niet. -/
@[artikel "34b", artikel "47b", artikel "50fa", artikel "58b", artikel "67a", artikel "80a", artikel "90a"]
def Begrotingsgang.kadersOpTijd (b : Begrotingsgang) (h : Hoofdstuk) : Bool := h == .caribisch || b.kaders.any fun k => decide (k.nr < Datum.nr ⟨b.jaar - 1, 4, 30⟩)

/-- Art. 35 lid 1 en gelijke artikelen: hoeveel weken de raden het ontwerp vooraf hebben: twaalf, in Caribisch Nederland zes (art. 135 lid 1). -/
@[artikel "35" 1, artikel "48" 1, artikel "50g" 1, artikel "59" 1, artikel "68" 1, artikel "81" 1, artikel "91" 1, artikel "135" 1]
def Hoofdstuk.ontwerpWeken (h : Hoofdstuk) : Nat := if h == .caribisch then 6 else 12

@[inherit_doc Hoofdstuk.ontwerpWeken, artikel "35" 1, artikel "48" 1, artikel "50g" 1, artikel "59" 1, artikel "68" 1, artikel "81" 1, artikel "91" 1, artikel "135" 1]
def Begrotingsgang.ontwerpOpTijd (b : Begrotingsgang) (h : Hoofdstuk) : Bool := decide (b.ontwerp.nr + weken h.ontwerpWeken ≤ b.aangeboden.nr)

/-- Art. 35 lid 3 en 4 en gelijke artikelen: de zienswijzen zitten bij het ontwerp, en de raden kregen antwoord vóór de vaststelling. In art. 59 lid 4 (gemeenten met provincies) ontbreken de woorden
"voorafgaande aan het vaststellen van de begroting"; dan is een later antwoord ook goed. -/
@[artikel "35" 3, artikel "35" 4, artikel "48" 3, artikel "48" 4, artikel "50g" 3, artikel "50g" 4, artikel "59" 3, artikel "59" 4, artikel "68" 3, artikel "68" 4, artikel "81" 3, artikel "81" 4,
  artikel "91" 3, artikel "91" 4, artikel "135" 3, artikel "135" 4]
def Begrotingsgang.radenBeantwoord (b : Begrotingsgang) (h : Hoofdstuk) : Bool :=
  b.zienswijzenGevoegd && b.antwoord.any fun a => h == .gemeentenProvincies || decide (a.nr ≤ b.vastgesteld.nr)

/-- Art. 34 lid 1 en gelijke artikelen: vastgesteld in het jaar vóór het begrotingsjaar. -/
@[artikel "34" 1, artikel "47" 1, artikel "50f" 1, artikel "58" 1, artikel "67" 1, artikel "80" 1, artikel "90" 1, artikel "134" 1]
def Begrotingsgang.vastgesteldOpTijd (b : Begrotingsgang) : Bool := b.vastgesteld.jaar + 1 == b.jaar

/-- Art. 34 lid 2 en 50f lid 2: binnen hoeveel weken na de vaststelling de begroting wordt ingezonden: twee, bij waterschappen vier. -/
@[artikel "34" 2, artikel "47" 2, artikel "50f" 2, artikel "58" 2, artikel "67" 2, artikel "80" 2, artikel "90" 2]
def Hoofdstuk.inzendWeken (h : Hoofdstuk) : Nat := if h == .waterschappen then 4 else 2

/-- Art. 34 lid 2 en gelijke artikelen: de laatste dag van inzending: die weken na de vaststelling, "doch in ieder geval vóór 15 september". -/
@[artikel "34" 2, artikel "47" 2, artikel "50f" 2, artikel "58" 2, artikel "67" 2, artikel "80" 2, artikel "90" 2]
def Begrotingsgang.inzendenUiterlijk (b : Begrotingsgang) (h : Hoofdstuk) : Dag := min (b.vastgesteld.nr + weken h.inzendWeken) (Datum.nr ⟨b.jaar - 1, 9, 14⟩)

/-- Art. 34 lid 2: op tijd ingezonden. In Caribisch Nederland hoeft alleen de jaarrekening te worden ingezonden (art. 134 lid 3). -/
@[artikel "34" 2, artikel "47" 2, artikel "50f" 2, artikel "58" 2, artikel "67" 2, artikel "80" 2, artikel "90" 2, artikel "134" 3]
def Begrotingsgang.ingezondenOpTijd (b : Begrotingsgang) (h : Hoofdstuk) : Bool := h == .caribisch || (decide (b.vastgesteld.nr ≤ b.ingezonden.nr) && decide (b.ingezonden.nr ≤ b.inzendenUiterlijk h))

/-- De hele gang is volgens de wet verlopen. -/
@[artikel "34" 1, artikel "34" 2, artikel "34b", artikel "35" 1, artikel "35" 4]
def Begrotingsgang.inOrde (b : Begrotingsgang) (h : Hoofdstuk) : Bool :=
  b.kadersOpTijd h && b.ontwerpOpTijd h && b.radenBeantwoord h && decide (b.aangeboden.nr ≤ b.vastgesteld.nr) && b.vastgesteldOpTijd && b.ingezondenOpTijd h

/-- **De ontwerpbegroting moet uiterlijk 22 juni de deur uit**, twaalf weken voor de laatste dag van inzending. Eerder dan dat jaar ervoor kan het bestuur niet op tijd zijn, hoe snel het ook besluit. -/
theorem ontwerp_uiterlijk (b : Begrotingsgang) (h : Hoofdstuk) (hc : h ≠ .caribisch) (ho : b.inOrde h = true) : b.ontwerp.nr + weken 12 ≤ Datum.nr ⟨b.jaar - 1, 9, 14⟩ := by
  have h12 : h.ontwerpWeken = 12 := by simp [Hoofdstuk.ontwerpWeken, hc]
  have hc' : (h == .caribisch) = false := by simpa using hc
  simp only [Begrotingsgang.inOrde, Begrotingsgang.ontwerpOpTijd, Begrotingsgang.ingezondenOpTijd, h12, hc', Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨⟨⟨_, h1⟩, _⟩, h2⟩, _⟩, h3, h4⟩ := ho
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.min_le_right _ _))))

theorem ontwerp_22juni : (Datum.mk 2026 6 22).nr + weken 12 = Datum.nr ⟨2026, 9, 14⟩ := by decide +kernel

/-- Een begroting voor 2027 volgens het boekje. -/
def voorbeeldgang : Begrotingsgang where
  jaar := 2027
  kaders := some ⟨2026, 4, 29⟩
  ontwerp := ⟨2026, 4, 9⟩
  aangeboden := ⟨2026, 7, 2⟩
  antwoord := some ⟨2026, 7, 1⟩
  vastgesteld := ⟨2026, 7, 2⟩
  ingezonden := ⟨2026, 7, 16⟩

/-- Elke stap telt: één dag te laat, en de gang klopt niet. -/
theorem begrotingsgang_elkeEis : let b := voorbeeldgang
    b.inOrde .gemeenten = true ∧ { b with kaders := some ⟨2026, 4, 30⟩ }.inOrde .gemeenten = false ∧ { b with kaders := none }.inOrde .gemeenten = false ∧ { b with ontwerp := ⟨2026, 4, 10⟩ }.inOrde .gemeenten = false ∧
    { b with zienswijzenGevoegd := false }.inOrde .gemeenten = false ∧ { b with antwoord := none }.inOrde .gemeenten = false ∧ { b with antwoord := some ⟨2026, 7, 3⟩ }.inOrde .gemeenten = false ∧
    { b with aangeboden := ⟨2026, 7, 3⟩ }.inOrde .gemeenten = false ∧ { b with jaar := 2026, kaders := some ⟨2025, 4, 1⟩ }.inOrde .gemeenten = false ∧ { b with ingezonden := ⟨2026, 7, 17⟩ }.inOrde .gemeenten = false ∧
    { b with ingezonden := ⟨2026, 7, 1⟩ }.inOrde .gemeenten = false := by decide +kernel

/-- Vaststelling hoort in het jaar vóór het begrotingsjaar, niet eerder en niet later. -/
theorem vastgesteld_jaar : [2025, 2026, 2027].map (fun j => { voorbeeldgang with vastgesteld := ⟨j, 7, 2⟩ }.vastgesteldOpTijd) = [false, true, false] := by decide

/-- De verschillen per hoofdstuk: waterschappen hebben vier weken om in te zenden, bij gemeenten met provincies mag het antwoord aan de raden later komen, en in Caribisch Nederland zijn zes weken genoeg en
zijn er geen kaders. -/
theorem begrotingsgang_verschillen : let b := voorbeeldgang
    Hoofdstuk.europees.filter ({ b with ingezonden := ⟨2026, 7, 30⟩ }.inOrde ·) = [.waterschappen] ∧ { b with ingezonden := ⟨2026, 7, 31⟩ }.inOrde .waterschappen = false ∧
    Hoofdstuk.europees.filter ({ b with antwoord := some ⟨2026, 7, 3⟩ }.inOrde ·) = [.gemeentenProvincies] ∧ { b with ontwerp := ⟨2026, 5, 21⟩, kaders := none }.inOrde .caribisch = true ∧
    { b with ontwerp := ⟨2026, 5, 22⟩ }.inOrde .caribisch = false := by decide +kernel

/-- **Een samenwerkingsverband moet zijn begroting twee maanden eerder inzenden dan een gemeente**: vóór 15 september in plaats van vóór 15 november (art. 191 lid 2 Gemeentewet). -/
theorem inzending_eerderDanGemeente : let b : Begrotingsgang := { voorbeeldgang with vastgesteld := ⟨2026, 9, 10⟩ }
    let g : Gemeentewet.Begrotingsprocedure := ⟨⟨2027, ⟨0, 0, true⟩, []⟩, ⟨2026, 8, 1⟩, ⟨2026, 9, 10⟩, ⟨2026, 9, 10⟩, ⟨2026, 9, 24⟩⟩
    b.inzendenUiterlijk .gemeenten = Datum.nr ⟨2026, 9, 14⟩ ∧ g.inzendenUiterlijk = Datum.nr ⟨2026, 9, 24⟩ ∧ b.inzendenUiterlijk .waterschappen = Datum.nr ⟨2026, 9, 14⟩ := by decide +kernel

/-! ## Aan wie, en de jaarrekening -/

/-- Een stuk dat naar de toezichthouder gaat. -/
@[artikel "34" 2, artikel "34" 4, artikel "134" 3]
inductive Stuk where
  | begroting | jaarrekening
  deriving DecidableEq, Repr

/-- Art. 34 lid 2 en 4 en gelijke artikelen: aan wie begroting en jaarrekening gaan. In Caribisch Nederland gaat alleen de jaarrekening, naar het College financieel toezicht. -/
@[artikel "34" 2, artikel "34" 4, artikel "47" 2, artikel "47" 4, artikel "50f" 2, artikel "50f" 4, artikel "58" 2, artikel "58" 4, artikel "67" 2, artikel "67" 4, artikel "80" 2, artikel "80" 4,
  artikel "90" 2, artikel "90" 4, artikel "134" 3]
def Stuk.naar (s : Stuk) (h : Hoofdstuk) : Option Toezichtsorgaan :=
  if h == .caribisch then (if s == .jaarrekening then some .collegeFinancieelToezicht else none) else some h.toezicht

/-- Per hoofdstuk, van I tot en met VII en XIa. -/
theorem stuk_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map Stuk.begroting.naar = [some .gedeputeerdeStaten, some .ministerBZK, some .gedeputeerdeStaten, some .ministerBZK, some .gedeputeerdeStaten,
    some .ministerBZK, some .ministerBZK, none] ∧ (∀ h ∈ Hoofdstuk.europees, Stuk.jaarrekening.naar h = Stuk.begroting.naar h) ∧ Stuk.jaarrekening.naar .caribisch = some .collegeFinancieelToezicht := by decide

/-- De jaarrekening van één jaar (art. 34 lid 3 en 4). -/
@[artikel "34" 3, artikel "34" 4, artikel "47" 3, artikel "47" 4, artikel "50f" 3, artikel "50f" 4, artikel "58" 3, artikel "58" 4, artikel "67" 3, artikel "67" 4, artikel "80" 3, artikel "80" 4,
  artikel "90" 3, artikel "90" 4, artikel "134" 2, artikel "134" 3]
structure Jaarrekening where
  boekjaar : Nat
  vastgesteld : Datum
  ingezonden : Datum
  deriving DecidableEq, Repr

/-- Art. 34 lid 3 en 4 en gelijke artikelen: vastgesteld in het jaar na het boekjaar, en ingezonden binnen twee weken, in elk geval vóór 15 juli. Hier zijn alle hoofdstukken gelijk, ook dat van de
waterschappen. -/
@[artikel "34" 3, artikel "34" 4, artikel "47" 3, artikel "47" 4, artikel "50f" 3, artikel "50f" 4, artikel "58" 3, artikel "58" 4, artikel "67" 3, artikel "67" 4, artikel "80" 3, artikel "80" 4,
  artikel "90" 3, artikel "90" 4, artikel "134" 2, artikel "134" 3]
def Jaarrekening.opTijd (j : Jaarrekening) : Bool :=
  j.vastgesteld.jaar == j.boekjaar + 1 && decide (j.vastgesteld.nr ≤ j.ingezonden.nr) && decide (j.ingezonden.nr ≤ min (j.vastgesteld.nr + weken 2) (Datum.nr ⟨j.boekjaar + 1, 7, 14⟩))

/-- Elke eis telt: twee weken, en hoe dan ook uiterlijk 14 juli. -/
theorem jaarrekening_elkeEis : (Jaarrekening.mk 2025 ⟨2026, 6, 1⟩ ⟨2026, 6, 15⟩).opTijd = true ∧ (Jaarrekening.mk 2025 ⟨2026, 6, 1⟩ ⟨2026, 6, 16⟩).opTijd = false ∧ (Jaarrekening.mk 2025 ⟨2026, 7, 10⟩ ⟨2026, 7, 14⟩).opTijd = true ∧
    (Jaarrekening.mk 2025 ⟨2026, 7, 10⟩ ⟨2026, 7, 15⟩).opTijd = false ∧ (Jaarrekening.mk 2024 ⟨2026, 6, 1⟩ ⟨2026, 6, 15⟩).opTijd = false ∧ (Jaarrekening.mk 2025 ⟨2026, 6, 1⟩ ⟨2026, 5, 31⟩).opTijd = false := by decide +kernel

/-! ## Het publiek, wijzigingen en de overige begrotingsregels (art. 35 lid 2 en 5–8) -/

/-- Art. 35 lid 2 en gelijke leden: de deelnemers leggen het ontwerp voor ieder ter inzage, en stellen het "tegen betaling van de kosten" verkrijgbaar. -/
@[artikel "35" 2, artikel "48" 2, artikel "50g" 2, artikel "59" 2, artikel "68" 2, artikel "81" 2, artikel "91" 2, artikel "135" 2]
def publiekVoldaan (terInzageDoorDeelnemers verkrijgbaar : Bool) (prijs kosten : Nat) : Bool := terInzageDoorDeelnemers && verkrijgbaar && decide (prijs ≤ kosten)

/-- Een kopie mag geld kosten, maar niet meer dan zij kost. -/
theorem publiek_elkeEis (a b : Bool) (k : Nat) : publiekVoldaan a b k k = (a && b) ∧ publiekVoldaan true true (k + 1) k = false := by simp [publiekVoldaan]

/-- Art. 35 lid 6 en gelijke leden: moet deze begrotingswijziging dezelfde weg gaan (lid 1, 3, 4 en 5)? Tenzij de regeling deze soort heeft uitgezonderd. Lid 2, de terinzagelegging, noemt lid 6 niet. -/
@[artikel "35" 6, artikel "48" 6, artikel "50g" 6, artikel "59" 6, artikel "68" 6, artikel "81" 6, artikel "91" 6, artikel "135" 6]
def geldtBijWijziging (lid : Nat) (soortUitgezonderd : Bool) : Bool := [1, 3, 4, 5].contains lid && !soortUitgezonderd

/-- **Een begrotingswijziging gaat wel langs de raden, maar hoeft niet ter inzage voor het publiek.** -/
theorem wijziging_leden : [1, 2, 3, 4, 5].map (geldtBijWijziging · false) = [true, false, true, true, true] ∧ [1, 2, 3, 4, 5].map (geldtBijWijziging · true) = [false, false, false, false, false] := by decide

/-- Art. 35 lid 5 en gelijke leden: aan wie de raden hun mening over de vastgestelde begroting kwijt kunnen: de toezichthouder. In Caribisch Nederland het College financieel toezicht, dat de begroting zelf
niet krijgt toegezonden. -/
@[artikel "35" 5, artikel "48" 5, artikel "50g" 5, artikel "59" 5, artikel "68" 5, artikel "81" 5, artikel "91" 5, artikel "135" 5]
def zienswijzeAchterafBij (h : Hoofdstuk) : Toezichtsorgaan := if h == .caribisch then .collegeFinancieelToezicht else h.toezicht

/-- Klagen kan steeds bij wie de begroting ontvangt, behalve in Caribisch Nederland. -/
theorem zienswijzeAchteraf (h : Hoofdstuk) : (Stuk.begroting.naar h = some (zienswijzeAchterafBij h) ↔ h ≠ .caribisch) ∧ Stuk.jaarrekening.naar h = some (zienswijzeAchterafBij h) := by cases h <;> decide

/-- De begrotingsregels van een andere wet: de wet, het eerste en het laatste artikel. -/
@[artikel "35" 7, artikel "48" 7, artikel "50g" 7]
structure Begrotingsregels where
  wet : String
  van : String
  totEnMet : String
  deriving DecidableEq, Repr

/-- Art. 35 lid 7, 48 lid 7, 50g lid 7, 59 lid 7, 68 lid 7 en 8, 81 lid 7 en 8 en 91 lid 7 en 8: welke begrotingsregels aanvullend gelden. In V, VI en VII gelden die van de waterschappen als alleen
waterschappen bevoegdheden overdroegen. Lid 8 zegt "In afwijking van het zesde lid", maar bedoelt het zevende. Caribisch Nederland heeft geen zo'n lid. -/
@[artikel "35" 7, artikel "48" 7, artikel "50g" 7, artikel "59" 7, artikel "68" 7, artikel "68" 8, artikel "81" 7, artikel "81" 8, artikel "91" 7, artikel "91" 8]
def Hoofdstuk.begrotingsregels (h : Hoofdstuk) (o : Overdragers) : Option Begrotingsregels :=
  if h == .caribisch then none
  else if h == .waterschappen then some ⟨"Waterschapswet", "98", "109c"⟩
  else if h.overheden.contains .waterschap && o.waterschappen && !o.gemeenten && !o.provincies then some ⟨"Waterschapswet", "98a", "109c"⟩
  else if h.metProvincie then some ⟨"Provinciewet", "190", "219"⟩
  else some ⟨"Gemeentewet", "186", "213"⟩

vereist Waterschapswet art "98a" voor Hoofdstuk.begrotingsregels omdat "de begrotingsregels van het waterschap"

/-- **Dragen in een regeling met een provincie alleen gemeenten iets over, dan gelden toch de begrotingsregels van de provincie**, hoewel voor het toezicht hoofdstuk I geldt. -/
theorem begrotingsregels_tabel : let alles : Overdragers := ⟨true, true, true⟩; let alleenW : Overdragers := ⟨false, false, true⟩
    Hoofdstuk.europees.map (fun h => (h.begrotingsregels alles).map (·.wet)) = [some "Gemeentewet", some "Provinciewet", some "Waterschapswet", some "Provinciewet", some "Gemeentewet", some "Provinciewet", some "Provinciewet"] ∧
    [Hoofdstuk.gemeentenWaterschappen, .alleDrie, .provinciesWaterschappen].map (·.begrotingsregels alleenW) = [some ⟨"Waterschapswet", "98a", "109c"⟩, some ⟨"Waterschapswet", "98a", "109c"⟩, some ⟨"Waterschapswet", "98a", "109c"⟩] ∧
    Hoofdstuk.gemeentenProvincies.begrotingsregels ⟨true, false, false⟩ = some ⟨"Provinciewet", "190", "219"⟩ ∧ Hoofdstuk.gemeentenProvincies.regime ⟨true, false, false⟩ = some .gemeenten ∧
    Hoofdstuk.gemeenten.begrotingsregels alleenW = some ⟨"Gemeentewet", "186", "213"⟩ ∧ Hoofdstuk.waterschappen.begrotingsregels alles = some ⟨"Waterschapswet", "98", "109c"⟩ ∧ Hoofdstuk.caribisch.begrotingsregels alles = none ∧
    Hoofdstuk.gemeentenWaterschappen.begrotingsregels ⟨true, false, false⟩ = some ⟨"Gemeentewet", "186", "213"⟩ := by decide

/-- Een begroting van een samenwerkingsverband, zoals elke wet haar bekijkt: gemeente en provincie naar structurele baten en lasten, het waterschap naar alle baten en lasten (art. 99 lid 3 Waterschapswet). -/
@[artikel "35" 7, artikel "48" 7, artikel "50g" 7]
structure Begrotingscijfers where
  structureel : Gemeentewet.Begroting
  geheel : Waterschapswet.Begroting
  deriving DecidableEq, Repr

/-- Art. 35 lid 7 met art. 189 lid 2 Gemeentewet, art. 48 lid 7 en gelijke leden met art. 193 lid 2 Provinciewet, en art. 50g lid 7 en gelijke leden met art. 99 lid 3 Waterschapswet: ook een samenwerkingsverband stelt alleen een begroting vast die in evenwicht is, of dat
aannemelijk wordt. `none`: Caribisch Nederland heeft geen zo'n lid. -/
@[artikel "35" 7, artikel "48" 7, artikel "50g" 7, artikel "59" 7, artikel "68" 7, artikel "68" 8, artikel "81" 7, artikel "81" 8, artikel "91" 7, artikel "91" 8]
def evenwichtVoldoet (h : Hoofdstuk) (o : Overdragers) (b : Begrotingscijfers) : Option Bool :=
  match (h.begrotingsregels o).map (·.wet) with
  | some "Gemeentewet" => some b.structureel.evenwichtVoldoet
  | some "Provinciewet" => some (Provinciewet.evenwichtVoldoet b.structureel)
  | some "Waterschapswet" => some b.geheel.evenwichtVoldoet
  | _ => none

/-- Een tekort dat nooit goedkomt, kan een openbaar lichaam van gemeenten niet begroten, en een van provincies ook niet. -/
theorem evenwicht (o : Overdragers) (b : Begrotingscijfers) : evenwichtVoldoet .gemeenten o b = some b.structureel.evenwichtVoldoet ∧ evenwichtVoldoet .provincies o b = some (Provinciewet.evenwichtVoldoet b.structureel) ∧ evenwichtVoldoet .caribisch o b = none ∧
    evenwichtVoldoet .provincies o { b with structureel := ⟨2027, ⟨90, 100, true⟩, [⟨90, 100, true⟩]⟩ } = some false ∧ evenwichtVoldoet .gemeentenProvincies ⟨true, false, false⟩ b = some (Provinciewet.evenwichtVoldoet b.structureel) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Een samenwerkingsverband van waterschappen mag een structureel tekort met eenmalig geld dekken; doet er een gemeente mee die iets overdraagt, dan niet.** Met alleen overdrachten van waterschappen gelden in een gemengde regeling ook hun soepeler regels. -/
theorem evenwicht_waterschap (o : Overdragers) : let b : Begrotingscijfers := ⟨⟨2027, ⟨90, 100, true⟩, []⟩, ⟨2027, ⟨100, 100⟩, [], none⟩⟩
    evenwichtVoldoet .waterschappen o b = some true ∧ evenwichtVoldoet .gemeentenWaterschappen ⟨false, false, true⟩ b = some true ∧ evenwichtVoldoet .gemeentenWaterschappen ⟨true, false, true⟩ b = some false := ⟨rfl, by decide, by decide⟩

/-- De eerste en laatste artikelen die art. 50g lid 7 noemt, "98 tot en met 109c", zijn die over kosten en onderzoek in de Waterschapswet; de andere hoofdstukken beginnen pas bij art. 98a, en slaan zo de verdeling van de kosten over. -/
theorem begrotingsregels_waterschap (o : Overdragers) (r : Waterschapswet.Art98a_Regel) (a : Bool) : (Hoofdstuk.waterschappen.begrotingsregels o).map (fun x => (x.van, x.totEnMet)) = some ("98", "109c") ∧
    (Hoofdstuk.gemeentenWaterschappen.begrotingsregels ⟨false, false, true⟩).map (·.van) = some "98a" ∧ r.grondslag.nageleefd (some .krachtensWet) = true ∧ Waterschapswet.art109c_magOnderzoeken a = true ∧ (Waterschapswet.Taakkosten.mk true false false false).betalers = [.waterschap] := by
  cases r <;> exact ⟨rfl, by decide, by decide, rfl, by decide⟩

/-- De eerste en laatste artikelen die art. 48 lid 7 noemt, "190 tot en met 219", zijn die over inrichting en controle in de Provinciewet; art. 190 lid 8 en 219 zelf vallen er dus onder. -/
theorem begrotingsregels_provincie (o : Overdragers) (r : Gemeentewet.Art186_Regel) (a : Bool) : (Hoofdstuk.provincies.begrotingsregels o).map (fun x => (x.van, x.totEnMet)) = some ("190", "219") ∧ (Provinciewet.art190_grondslag r).nageleefd (some .krachtensWet) = true ∧
    Provinciewet.art219_magOnderzoeken a = true := by cases r <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Verantwoording van geld van het Rijk (art. 34a, 47a en 58a) -/

/-- Een samenwerkingsverband met geld uit een specifieke uitkering (art. 34a lid 1). -/
@[artikel "34a" 1, artikel "47a" 1, artikel "58a" 1]
structure Rijksgeld where
  /-- Rechtstreeks van het Rijk. -/
  vanRijk : Bool
  /-- Van een deelnemer, uit diens specifieke uitkering. -/
  viaDeelnemer : Bool
  deriving DecidableEq, Repr

/-- Art. 34a, 47a en 58a lid 1: moet het samenwerkingsverband zich net als een gemeente bij de minister verantwoorden? Alleen hoofdstuk I, II en IV hebben zo'n artikel. -/
@[artikel "34a" 1, artikel "47a" 1, artikel "58a" 1]
def Rijksgeld.verantwoorden (r : Rijksgeld) (h : Hoofdstuk) : Bool := (h == .gemeenten || h == .provincies || h == .gemeentenProvincies) && (r.vanRijk || r.viaDeelnemer)

vereist FinancieleVerhoudingswet art "15a" voor Rijksgeld omdat "wat een specifieke uitkering is"
vereist FinancieleVerhoudingswet art "17a" voor Rijksgeld.verantwoorden omdat "de informatie voor de verantwoording"
vereist FinancieleVerhoudingswet art "17b" voor Rijksgeld.verantwoorden omdat "wat er gebeurt als die informatie uitblijft"

/-- **Zodra er een waterschap meedoet, ontbreekt de plicht om rijksgeld apart te verantwoorden**, ook als het via een gemeente komt. -/
theorem rijksgeld_waar (a b : Bool) : Hoofdstuk.europees.filter ((Rijksgeld.mk true true).verantwoorden ·) = [.gemeenten, .provincies, .gemeentenProvincies] ∧ (Rijksgeld.mk a b).verantwoorden .gemeenten = (a || b) ∧
    (Rijksgeld.mk true true).verantwoorden .caribisch = false := by cases a <;> cases b <;> decide

/-- Art. 34a lid 2 onder b en gelijke onderdelen, met art. 186 lid 8 Gemeentewet: volgt het samenwerkingsverband een aanwijzing over informatie niet op, dan kunnen de ministers de betalingen opschorten aan
"de gemeenten die aan de regeling deelnemen". Voor een deelnemende provincie geldt art. 190 lid 8 Provinciewet (art. 47a lid 2). `deelnemer`: doet deze gemeente of provincie mee? -/
@[artikel "34a" 1, artikel "34a" 2, artikel "47a" 1, artikel "47a" 2, artikel "58a" 1, artikel "58a" 2]
def betalingOpgeschort (deelnemer aanwijzingOpgevolgd beideMinisters : Bool) (aantalWeken : Nat) (isProvincie : Bool := false) : Bool :=
  deelnemer && if isProvincie then Provinciewet.art190_lid8_opschorting aanwijzingOpgevolgd beideMinisters aantalWeken else Gemeentewet.art186_lid8_opschorting aanwijzingOpgevolgd beideMinisters aantalWeken

/-- **Voor slordige cijfers van een samenwerkingsverband betalen de deelnemers**: hun uitkering uit het gemeentefonds blijft liggen, tot zesentwintig weken. -/
theorem opschorting_deelnemers : betalingOpgeschort true false true 26 true = true ∧ betalingOpgeschort true false true 27 true = false ∧ betalingOpgeschort false false true 26 true = false ∧ betalingOpgeschort true true true 26 true = false ∧ betalingOpgeschort true false true 26 = true ∧ betalingOpgeschort true false true 27 = false ∧ betalingOpgeschort false false true 26 = false ∧ betalingOpgeschort true true true 26 = false ∧
    betalingOpgeschort true false false 26 = false := by decide

end Wetgeving.WetGemeenschappelijkeRegelingen
