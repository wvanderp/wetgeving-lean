import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Categorie

/-!
# Regeling aanwijzing consumentenvuurwerk: art. 1–3 en bijlagen I en II

Bron: BWBR0027932, toestand 1 januari 2024 (`BWBR0027932_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0027932/2024-02-09>

De regeling berust op art. 2.1.1 Vuurwerkbesluit. Art. 4 en bijlage III (theatervuurwerk) zijn
vervallen. Art. 5 trekt een oudere regeling in; art. 6 en 7 zijn slotbepalingen.

Keuzes:
* Gewichten zijn natuurlijke getallen in **microgram**; de kleinste grens is 1,6 milligram.
* "of maximaal 10 gram zwart buskruit of maximaal 4 gram nitraat/metaal of maximaal 2 gram
  perchloraat/metaal" is een grens per stof. Volgens art. 2 lid 1 onder c geldt voor een andere
  stof de grens van perchloraat/metaal.
* De bijlagen noemen eisen aan de samenstelling ("waarvan de basis bestaat uit …"). Die zijn
  een lijst toegestane bases, elk met een eigen maximum.
* Batterijen, combinaties en samengesteld vuurwerk bestaan uit onderdelen die aan de eigen eisen
  voldoen. De nesting heeft daarom drie vaste niveaus: `Artikel`, `Geheel` en `Vuurwerk`.
* Of het artikel bestemd is om het genoemde effect te bewerkstelligen (art. 2 lid 1 onder a) is
  een feit over het artikel.
-/

namespace Wetgeving.RegelingAanwijzingConsumentenvuurwerk

open Wetgeving.Vuurwerkbesluit (Categorie)

/-- Gewicht in microgram. -/
abbrev Gewicht := Nat

def mg (n : Nat) : Gewicht := 1000 * n
def gram (n : Nat) : Gewicht := 1000000 * n

/-- Art. 1: de stof van een burstlading of knallading. -/
@[artikel "1"]
inductive Lading where
  | zwartBuskruit
  | nitraatMetaal
  | perchloraatMetaal
  /-- Zilverfulminaat: alleen in bijlage II. -/
  | zilverfulminaat
  | andere
  deriving DecidableEq, Repr

/-- De basis van de pyrotechnische stoffen, voor zover een bijlage die voorschrijft. -/
inductive Basis where
  /-- Kaliumchloraat en rode fosfor. -/
  | kaliumchloraatRodeFosfor
  | zilverfulminaat
  /-- Nitrocellulose met een massafractie nitraat van maximaal 12,6 %. -/
  | nitrocelluloseTot12_6
  /-- Dezelfde nitrocellulose, zonder aanvullende oxiderende stoffen. -/
  | nitrocelluloseZonderOxidator
  | zwartBuskruit
  | andere
  deriving DecidableEq, Repr

/-! ## De bijlagen als tabel -/

/-- De enkelvoudige artikelen: de rijen van bijlage I en II, en de Romeinse kaars en
enkelschotsbuis, die bijlage I alleen als onderdeel van een batterij of combinatie toelaat. -/
inductive Soort where
  -- bijlage I
  | batterijEnkelschotsbuizen | flitstablettenF2 | fontein | grondmobiel | grondtolF2
  | springtol | mijn | stijgtol | draaizon
  -- bijlage I, alleen als onderdeel
  | romeinseKaars | enkelschotsbuis
  -- bijlage II
  | bengaalsVuur | bengaalseLucifer | bengaalseFakkel | kerstcracker | knetterpellets
  | flitstablettenF1 | fonteinBinnenshuis | fonteinBuitenshuis | grondtolF1 | schertslucifer
  | confettibom | slang | trektouwtje | sterretje | tafelbom | knalerwt
  deriving DecidableEq, Repr

/-- De bijlage waarin een soort als zelfstandig artikel staat. -/
inductive Bijlage where
  | i | ii | alleenOnderdeel
  deriving DecidableEq, Repr

def Soort.bijlage : Soort → Bijlage
  | .batterijEnkelschotsbuizen | .flitstablettenF2 | .fontein | .grondmobiel | .grondtolF2
  | .springtol | .mijn | .stijgtol | .draaizon => .i
  | .romeinseKaars | .enkelschotsbuis => .alleenOnderdeel
  | _ => .ii

/-- Een pyrotechnische unit of compartiment (art. 1). -/
structure Eenheid where
  gewicht : Gewicht
  /-- De burstlading: stof en gewicht. -/
  burst : Option (Lading × Gewicht) := none
  /-- Gewicht van een effectlading met fluiteffect (alleen van belang voor draaizonnen). -/
  fluiteffect : Gewicht := 0
  deriving DecidableEq, Repr

/-- Feiten over een enkelvoudig artikel. -/
structure Artikel where
  /-- De soort waarvan het artikel het genoemde effect beoogt (art. 2 lid 1 onder a). -/
  soort : Soort
  categorie : Categorie
  /-- Totaal gewicht aan pyrotechnische stoffen of preparaten. -/
  gewicht : Gewicht
  eenheden : List Eenheid := []
  knallading : Option (Lading × Gewicht) := none
  basis : Basis := .andere
  /-- Gewicht van nitrocellulose (tot 12,6 %) als voortdrijvende lading, bij aanwezigheid van
  niet-pyrotechnische voorwerpen (mijnen). -/
  nitrocelluloseVoortdrijvend : Option Gewicht := none
  deriving DecidableEq, Repr

/-- De maxima van een burstlading per stof (gram zwart buskruit, nitraat/metaal,
perchloraat/metaal). -/
structure Burstgrens where
  zwart : Nat
  nitraat : Nat
  perchloraat : Nat

/-- Bijlage I met art. 2 lid 1 onder c: het maximum hangt af van de stof; een andere stof volgt
perchloraat/metaal. -/
def Burstgrens.staatToe (g : Burstgrens) : Lading × Gewicht → Bool
  | (.zwartBuskruit, w) => decide (w ≤ gram g.zwart)
  | (.nitraatMetaal, w) => decide (w ≤ gram g.nitraat)
  | (_, w) => decide (w ≤ gram g.perchloraat)

/-- 10 gram zwart buskruit, 4 gram nitraat/metaal of 2 gram perchloraat/metaal. -/
def burst10_4_2 : Burstgrens := ⟨10, 4, 2⟩

/-- 5, 2 of 1 gram (mijnen). -/
def burst5_2_1 : Burstgrens := ⟨5, 2, 1⟩

/-- Alle burstladingen van een artikel blijven onder de grens. -/
def burstBinnen (g : Burstgrens) (a : Artikel) : Bool :=
  a.eenheden.all fun e => e.burst.all g.staatToe

def aantalMetBurst (a : Artikel) : Nat := (a.eenheden.filter (·.burst.isSome)).length

def elkeEenheidTot (max : Gewicht) (a : Artikel) : Bool :=
  a.eenheden.all fun e => decide (e.gewicht ≤ max)

/-- Kolom "categorie" van de bijlagen. Bengaalse fakkels en sterretjes hebben twee rijen. -/
def Soort.categorieen : Soort → List Categorie
  | .bengaalseFakkel | .sterretje => [.f1, .f2]
  | s => match s.bijlage with
    | .ii => [.f1]
    | _ => [.f2]

/-- Kolom "maximaal toegestane gewicht" van bijlage I en II: het totale gewicht. -/
def maximumgewicht (s : Soort) (c : Categorie) (b : Basis) : Gewicht :=
  match s with
  | .batterijEnkelschotsbuizen => gram 500
  | .flitstablettenF2 => gram 30
  | .fontein => gram 100
  | .grondmobiel => gram 25
  | .grondtolF2 => gram 15
  | .springtol => gram 5
  | .mijn => gram 50
  | .stijgtol => gram 5
  | .draaizon => gram 40
  | .romeinseKaars => gram 50
  | .enkelschotsbuis => gram 25
  | .bengaalsVuur => gram 20
  | .bengaalseLucifer => gram 3
  | .bengaalseFakkel => if c = .f2 then gram 25 else mg 7500
  | .kerstcracker | .trektouwtje => if b = .zilverfulminaat then 1600 else mg 16
  | .knetterpellets => gram 3
  | .flitstablettenF1 => gram 2
  | .fonteinBinnenshuis | .fonteinBuitenshuis => mg 7500
  | .grondtolF1 => gram 5
  | .schertslucifer => mg 50
  | .confettibom => mg 16
  | .slang => gram 3
  | .sterretje => if c = .f2 then gram 30 else mg 7500
  | .tafelbom => gram 2
  | .knalerwt => 2500

/-- De voorgeschreven basis, als een rij die noemt. -/
def Soort.basis : Soort → Option (List Basis)
  | .stijgtol => some [.zwartBuskruit]
  | .kerstcracker | .trektouwtje => some [.kaliumchloraatRodeFosfor, .zilverfulminaat]
  | .confettibom => some [.kaliumchloraatRodeFosfor]
  | .fonteinBinnenshuis => some [.nitrocelluloseZonderOxidator]
  | .tafelbom => some [.nitrocelluloseTot12_6, .nitrocelluloseZonderOxidator]
  | .knalerwt => some [.zilverfulminaat]
  | _ => none

/-- De rij zegt "knallading is niet toegestaan". Bij flitstabletten (bijlage I) ontbreekt dat. -/
def Soort.knalladingVerboden (s : Soort) : Bool :=
  match s.bijlage with
  | .ii => false
  | _ => s != .flitstablettenF2

/-- De overige eisen in de laatste kolom (art. 2 lid 1 onder d). -/
def overigeEisen (a : Artikel) : Bool :=
  match a.soort with
  | .batterijEnkelschotsbuizen => elkeEenheidTot (gram 15) a && burstBinnen burst10_4_2 a
  | .grondmobiel => elkeEenheidTot (gram 3) a
  | .grondtolF2 => elkeEenheidTot (gram 8) a
  | .mijn => decide (aantalMetBurst a ≤ 5) && burstBinnen burst5_2_1 a &&
      a.nitrocelluloseVoortdrijvend.all fun w => decide (w ≤ gram 8)
  | .draaizon => a.eenheden.all fun e => decide (e.fluiteffect ≤ gram 5)
  | .romeinseKaars => decide (2 ≤ a.eenheden.length) && elkeEenheidTot (gram 10) a &&
      decide (aantalMetBurst a ≤ 5) && burstBinnen burst10_4_2 a
  | .enkelschotsbuis => burstBinnen burst10_4_2 a
  | .schertslucifer => a.knallading.all fun k =>
      k.1 == .zilverfulminaat && decide (k.2 ≤ 2500)
  | _ => true

/-- Art. 2 lid 1 onder b–d voor een enkelvoudig artikel, tegen de rij van zijn soort. -/
@[artikel "2" 1]
def Artikel.voldoetAanRij (a : Artikel) : Bool :=
  a.soort.categorieen.contains a.categorie &&
  decide (a.gewicht ≤ maximumgewicht a.soort a.categorie a.basis) &&
  a.soort.basis.all (·.contains a.basis) &&
  !(a.soort.knalladingVerboden && a.knallading.isSome) &&
  overigeEisen a

/-! ## Batterijen, combinaties en samengesteld vuurwerk -/

/-- Een artikel, of een batterij of combinatie van artikelen (bijlage I). -/
inductive Geheel where
  | los (a : Artikel)
  /-- Batterij van fonteinen, of van mijnen, of van Romeinse kaarsen. -/
  | batterij (categorie : Categorie) (onderdelen : List Artikel)
  /-- Combinatie van fonteinen, mijnen, Romeinse kaarsen en enkelschotsbuizen. -/
  | combinatie (categorie : Categorie) (onderdelen : List Artikel)
  deriving DecidableEq, Repr

def totaal (as : List Artikel) : Gewicht := (as.map (·.gewicht)).sum

def Geheel.gewicht : Geheel → Gewicht
  | .los a => a.gewicht
  | .batterij _ as | .combinatie _ as => totaal as

def Geheel.categorie : Geheel → Categorie
  | .los a => a.categorie
  | .batterij c _ | .combinatie c _ => c

/-- Bijlage I: de rijen "Batterij fonteinen of mijnen of Romeinse kaarsen" (200 gram, één soort)
en "Combinaties van …" (500 gram). -/
def Geheel.voldoetAanRij : Geheel → Bool
  | .los a => a.soort.bijlage != .alleenOnderdeel && a.voldoetAanRij
  | .batterij c as =>
      c == .f2 && !as.isEmpty && decide (totaal as ≤ gram 200) && as.all Artikel.voldoetAanRij &&
        [Soort.fontein, .mijn, .romeinseKaars].any fun s => as.all (·.soort == s)
  | .combinatie c as =>
      c == .f2 && !as.isEmpty && decide (totaal as ≤ gram 500) && as.all Artikel.voldoetAanRij &&
        as.all fun a =>
          [Soort.fontein, .mijn, .romeinseKaars, .enkelschotsbuis].contains a.soort

/-- Art. 2 lid 6: hoe de artikelen van samengesteld vuurwerk zijn verbonden. -/
@[artikel "2" 6]
structure Assemblage where
  /-- Eén aansteeklont en één reservelont. -/
  eenAansteekEnEenReservelont : Bool
  gemeenschappelijkePlaat : Bool
  /-- Aansteeklont aan reservelont, een gecertificeerd koord, of een combinatie. -/
  toegestaneKoppeling : Bool
  deriving DecidableEq, Repr

inductive Samenstel where
  | enkel (g : Geheel)
  /-- Bijlage I: "Samengesteld vuurwerk met twee lonten". -/
  | samengesteld (categorie : Categorie) (onderdelen : List Geheel) (a : Assemblage)
  deriving DecidableEq, Repr

/-- Art. 2 leden 2–5: kenmerken die voor alle consumentenvuurwerk gelden. -/
@[artikel "2"]
structure Uitvoering where
  /-- Lid 2: een externe ondersteuner; `some true` als het een plastic pin of metalen beugel is. -/
  externeOndersteuner : Option Bool := none
  /-- Lid 3. -/
  wrijvingsontsteker : Bool := false
  /-- Lid 4: een lanceerbuis; `some true` als het vuurwerk erin is bevestigd en de buis alleen
  voor eenmalig gebruik geschikt is. -/
  lanceerbuis : Option Bool := none
  /-- Lid 5: heeft als effect het genereren en verspreiden van rook. -/
  rookAlsEffect : Bool := false
  deriving DecidableEq, Repr

structure Vuurwerk where
  samenstel : Samenstel
  uitvoering : Uitvoering := {}
  deriving DecidableEq, Repr

def Samenstel.categorie : Samenstel → Categorie
  | .enkel g => g.categorie
  | .samengesteld c _ _ => c

/-- Art. 2 lid 1 onder b–d met bijlage I en II. Samengesteld vuurwerk: ten hoogste 2000 gram in
totaal, met lid 6 en zonder externe ondersteuning. -/
@[artikel "2" 1]
def art2_lid1_voldoetAanBijlage (v : Vuurwerk) : Bool :=
  match v.samenstel with
  | .enkel g => g.voldoetAanRij
  | .samengesteld c gs a =>
      c == .f2 && !gs.isEmpty && decide ((gs.map Geheel.gewicht).sum ≤ gram 2000) &&
        gs.all Geheel.voldoetAanRij && a.eenAansteekEnEenReservelont &&
        a.gemeenschappelijkePlaat && a.toegestaneKoppeling &&
        v.uitvoering.externeOndersteuner.isNone

/-- Art. 2 lid 3: alleen Bengaalse lucifers en schertslucifers mogen een wrijvingsontsteker
hebben. -/
@[artikel "2" 3]
def art2_lid3_wrijvingsontstekerToegestaan (v : Vuurwerk) : Bool :=
  match v.samenstel with
  | .enkel (.los a) => a.soort == .bengaalseLucifer || a.soort == .schertslucifer
  | _ => false

/-- Art. 2 leden 2–5. -/
@[artikel "2"]
def art2_lid2tot5_uitvoering (v : Vuurwerk) : Bool :=
  v.uitvoering.externeOndersteuner.all id &&
    (!v.uitvoering.wrijvingsontsteker || art2_lid3_wrijvingsontstekerToegestaan v) &&
    v.uitvoering.lanceerbuis.all id && !v.uitvoering.rookAlsEffect

/-- **Art. 2**: het vuurwerk is aangewezen als consumentenvuurwerk. -/
@[artikel "2"]
def art2_aangewezen (v : Vuurwerk) : Bool :=
  art2_lid1_voldoetAanBijlage v && art2_lid2tot5_uitvoering v

/-- **Art. 3**: aangewezen als fop- en schertsvuurwerk: een soort uit bijlage II die voldoet aan
art. 2 lid 1 onder a, b en d. (Onderdeel c speelt in bijlage II niet: daar staan geen
grenzen voor perchloraat/metaal.) -/
@[artikel "3"]
def art3_fopEnScherts (v : Vuurwerk) : Bool :=
  match v.samenstel with
  | .enkel (.los a) => a.soort.bijlage == .ii && a.voldoetAanRij
  | _ => false

/-! ## Eigenschappen -/

theorem Geheel.voldoetAanRij_categorie (g : Geheel) (h : g.voldoetAanRij = true) :
    g.categorie = .f1 ∨ g.categorie = .f2 := by
  cases g with
  | los a =>
    simp only [Geheel.voldoetAanRij, Artikel.voldoetAanRij, Bool.and_eq_true] at h
    have hc := h.2.1.1.1.1
    revert hc
    simp only [Geheel.categorie]
    cases a.soort <;> simp [Soort.categorieen, Soort.bijlage] <;> (intro hf; simp [hf])
  | batterij c as => simp [Geheel.voldoetAanRij] at h; right; exact h.1.1.1.1
  | combinatie c as => simp [Geheel.voldoetAanRij] at h; right; exact h.1.1.1.1

/-- Alle aangewezen vuurwerk is van categorie F1 of F2. APV 2:71 noemt ook F3: dat onderdeel
is leeg. -/
theorem art2_aangewezen_f1OfF2 (v : Vuurwerk) (h : art2_aangewezen v = true) :
    v.samenstel.categorie = .f1 ∨ v.samenstel.categorie = .f2 := by
  simp only [art2_aangewezen, Bool.and_eq_true] at h
  have h1 := h.1
  unfold art2_lid1_voldoetAanBijlage at h1
  cases hs : v.samenstel with
  | enkel g => rw [hs] at h1; exact Geheel.voldoetAanRij_categorie g h1
  | samengesteld c gs a =>
    rw [hs] at h1; simp at h1; right; exact h1.1.1.1.1.1.1.1

/-- Een losse vuurpijl of Romeinse kaars staat niet als artikel in de bijlagen: een losse
Romeinse kaars is nooit aangewezen. -/
theorem art2_losseRomeinseKaars (a : Artikel) (u : Uitvoering) (h : a.soort = .romeinseKaars) :
    art2_aangewezen ⟨.enkel (.los a), u⟩ = false := by
  simp [art2_aangewezen, art2_lid1_voldoetAanBijlage, Geheel.voldoetAanRij, h, Soort.bijlage]

/-- Een sterretje van 20 gram mag in categorie F2, niet in F1. -/
example :
    art2_aangewezen ⟨.enkel (.los { soort := .sterretje, categorie := .f2, gewicht := gram 20 }), {}⟩
      = true ∧
    art2_aangewezen ⟨.enkel (.los { soort := .sterretje, categorie := .f1, gewicht := gram 20 }), {}⟩
      = false := by decide

end Wetgeving.RegelingAanwijzingConsumentenvuurwerk
