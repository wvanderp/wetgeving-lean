import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Categorie

/-!
# Regeling aanwijzing consumentenvuurwerk: art. 1–3 en bijlagen I en II

Bron: BWBR0027932, toestand 28 december 2026. <https://wetten.overheid.nl/BWBR0027932/2026-12-28>

De regeling berust op art. 2.1.1 Vuurwerkbesluit. Art. 4 en bijlage III (theatervuurwerk) zijn
vervallen. Art. 5 trekt een oudere regeling in; art. 6 en 7 zijn slotbepalingen.

Keuzes:
* Gewichten zijn natuurlijke getallen in **microgram**; de kleinste grens is 1,6 milligram.
* "of maximaal 10 gram zwart buskruit of maximaal 4 gram nitraat/metaal of maximaal 0,75 gram
  perchloraat/metaal" is een grens per stof. Volgens art. 2 lid 1 onder c geldt voor een andere
  stof de grens van perchloraat/metaal.
* "een maximum van 5% burstlading per compartiment" (sinds 1 december 2025) lezen we als: ten hoogste
  5 % van het gewicht aan pyrotechnische stoffen in dat compartiment of die unit.
* "knallading, fluitlading en whirllading zijn niet toegestaan" (sinds 28 december 2026) staat alleen bij batterijen
  enkelschotsbuizen, Romeinse kaarsen, enkelschotsbuizen en mijnen. Bij de andere rijen is een fluit- of whirllading dus
  toegestaan, binnen het totale gewicht.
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
  /-- Fluitlading: het gewicht van de lading met een fluitend geluid als beoogd effect. -/
  fluitlading : Gewicht := 0
  /-- Whirllading: het gewicht van de lading die na ontsteking een ronddraaiend effect veroorzaakt. -/
  whirllading : Gewicht := 0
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

/-- De maxima van een burstlading per stof (zwart buskruit, nitraat/metaal, perchloraat/metaal). -/
structure Burstgrens where
  zwart : Gewicht
  nitraat : Gewicht
  perchloraat : Gewicht

/-- Bijlage I met art. 2 lid 1 onder c: het maximum hangt af van de stof; een andere stof volgt
perchloraat/metaal. -/
def Burstgrens.staatToe (g : Burstgrens) : Lading × Gewicht → Bool
  | (.zwartBuskruit, w) => decide (w ≤ g.zwart)
  | (.nitraatMetaal, w) => decide (w ≤ g.nitraat)
  | (_, w) => decide (w ≤ g.perchloraat)

/-- Bijlage I: de grenzen per soort. Alleen die voor perchloraat/metaal verschilt tussen de batterij, de Romeinse kaars en de
enkelschotsbuis; voor een mijn zijn ook de andere twee lager. -/
def Soort.burstgrens : Soort → Option Burstgrens
  | .batterijEnkelschotsbuizen => some ⟨gram 10, gram 4, mg 750⟩
  | .romeinseKaars => some ⟨gram 10, gram 4, mg 500⟩
  | .enkelschotsbuis => some ⟨gram 10, gram 4, mg 1250⟩
  | .mijn => some ⟨gram 5, gram 2, mg 500⟩
  | _ => none

/-- Bijlage I: "een maximum van 5% burstlading" per compartiment of pyrotechnische unit. -/
def Eenheid.burstTot5Procent (e : Eenheid) : Bool :=
  e.burst.all fun b => decide (b.2 * 20 ≤ e.gewicht)

/-- Alle burstladingen van een artikel blijven onder de grens van zijn soort en onder 5 %. -/
def burstBinnen (a : Artikel) : Bool :=
  a.eenheden.all fun e => e.burst.all (fun b => a.soort.burstgrens.all (·.staatToe b)) && e.burstTot5Procent

def aantalMetBurst (a : Artikel) : Nat := (a.eenheden.filter (·.burst.isSome)).length

/-- Bijlage I: de soorten waarbij sinds 28 december 2026 ook fluitlading en whirllading niet zijn toegestaan. -/
def Soort.fluitOfWhirlVerboden (s : Soort) : Bool :=
  s == .batterijEnkelschotsbuizen || s == .romeinseKaars || s == .enkelschotsbuis || s == .mijn

/-- Bijlage I: "fluitlading en whirllading zijn niet toegestaan", in geen enkele unit of compartiment. -/
def zonderFluitOfWhirl (a : Artikel) : Bool :=
  a.eenheden.all fun e => e.fluitlading == 0 && e.whirllading == 0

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
  | .batterijEnkelschotsbuizen => elkeEenheidTot (gram 15) a && burstBinnen a && zonderFluitOfWhirl a
  | .grondmobiel => elkeEenheidTot (gram 3) a
  | .grondtolF2 => elkeEenheidTot (gram 8) a
  | .mijn => decide (aantalMetBurst a ≤ 5) && burstBinnen a && zonderFluitOfWhirl a &&
      a.nitrocelluloseVoortdrijvend.all fun w => decide (w ≤ gram 8)
  | .draaizon => (a.eenheden.all fun e => decide (e.fluitlading ≤ gram 5)) &&
      decide ((a.eenheden.map (·.fluitlading)).sum ≤ gram 10)
  | .romeinseKaars => decide (2 ≤ a.eenheden.length) && elkeEenheidTot (gram 10) a &&
      decide (aantalMetBurst a ≤ 5) && burstBinnen a && zonderFluitOfWhirl a
  | .enkelschotsbuis => burstBinnen a && zonderFluitOfWhirl a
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

def Geheel.onderdelen : Geheel → List Artikel
  | .los a => [a]
  | .batterij _ as | .combinatie _ as => as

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
totaal, 5 % burstlading per unit, met lid 6 en zonder externe ondersteuning. -/
@[artikel "2" 1]
def art2_lid1_voldoetAanBijlage (v : Vuurwerk) : Bool :=
  match v.samenstel with
  | .enkel g => g.voldoetAanRij
  | .samengesteld c gs a =>
      c == .f2 && !gs.isEmpty && decide ((gs.map Geheel.gewicht).sum ≤ gram 2000) &&
        gs.all Geheel.voldoetAanRij &&
        (gs.all fun g => g.onderdelen.all fun x => x.eenheden.all Eenheid.burstTot5Procent) &&
        a.eenAansteekEnEenReservelont &&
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

/-- Alle aangewezen vuurwerk is van categorie F1 of F2. -/
theorem art2_aangewezen_f1OfF2 (v : Vuurwerk) (h : art2_aangewezen v = true) :
    v.samenstel.categorie = .f1 ∨ v.samenstel.categorie = .f2 := by
  simp only [art2_aangewezen, Bool.and_eq_true] at h
  have h1 := h.1
  unfold art2_lid1_voldoetAanBijlage at h1
  cases hs : v.samenstel with
  | enkel g => rw [hs] at h1; exact Geheel.voldoetAanRij_categorie g h1
  | samengesteld c gs a =>
    rw [hs] at h1; simp at h1; right; exact h1.1.1.1.1.1.1.1.1

/-- Een losse vuurpijl of Romeinse kaars staat niet als artikel in de bijlagen: een losse
Romeinse kaars is nooit aangewezen. -/
theorem art2_losseRomeinseKaars (a : Artikel) (u : Uitvoering) (h : a.soort = .romeinseKaars) :
    art2_aangewezen ⟨.enkel (.los a), u⟩ = false := by
  simp [art2_aangewezen, art2_lid1_voldoetAanBijlage, Geheel.voldoetAanRij, h, Soort.bijlage]

/-- De grenzen voor perchloraat/metaal sinds 1 december 2025: een batterij met een compartiment van 15 gram en 0,75 gram
burstlading mag nog net. Een milligram meer mag niet, en 0,75 gram in een compartiment van 14 gram ook niet: dat is
meer dan 5 %. -/
theorem art2_burstladingBatterij :
    let v (compartiment burst : Gewicht) : Vuurwerk := ⟨.enkel (.los {
      soort := .batterijEnkelschotsbuizen, categorie := .f2, gewicht := gram 100
      eenheden := [{ gewicht := compartiment, burst := some (.perchloraatMetaal, burst) }] }), {}⟩
    art2_aangewezen (v (gram 15) (mg 750)) = true ∧ art2_aangewezen (v (gram 15) (mg 751)) = false ∧
      art2_aangewezen (v (gram 14) (mg 750)) = false := by decide

/-- **Bevinding.** Een compartiment van een batterij weegt ten hoogste 15 gram. Met 5 % is de burstlading dan nooit zwaarder dan
0,75 gram, zodat de hogere grenzen voor zwart buskruit (10 gram) en nitraat/metaal (4 gram) niets meer toevoegen. -/
theorem art2_batterij_5procentBepaalt (e : Eenheid) (l : Lading) (w : Gewicht) (hb : e.burst = some (l, w))
    (hg : e.gewicht ≤ gram 15) (h5 : e.burstTot5Procent = true) : w ≤ mg 750 := by
  simp [Eenheid.burstTot5Procent, hb] at h5
  exact Nat.le_of_mul_le_mul_right (c := 20) (Nat.le_trans h5 hg) (by decide)

/-- Een draaizon mag 10 gram fluitlading hebben, verdeeld over compartimenten van ten hoogste 5 gram. -/
theorem art2_fluitladingDraaizon :
    let v (aantal : Nat) : Vuurwerk := ⟨.enkel (.los {
      soort := .draaizon, categorie := .f2, gewicht := gram 40
      eenheden := List.replicate aantal { gewicht := gram 5, fluitlading := gram 5 } }), {}⟩
    art2_aangewezen (v 2) = true ∧ art2_aangewezen (v 3) = false := by decide

/-- Sinds 28 december 2026 is elke fluit- of whirllading, hoe klein ook, verboden in de vier soorten die iets de lucht in schieten.
Een Romeinse kaars of enkelschotsbuis met zo'n lading kan dus ook geen deel zijn van een batterij of combinatie. -/
theorem art2_fluitOfWhirl_verboden (a : Artikel) (e : Eenheid) (he : e ∈ a.eenheden)
    (hs : a.soort.fluitOfWhirlVerboden = true)
    (hl : 0 < e.fluitlading ∨ 0 < e.whirllading) :
    a.voldoetAanRij = false ∧ (∀ c as, a ∈ as → (Geheel.batterij c as).voldoetAanRij = false) ∧
      ∀ c as, a ∈ as → (Geheel.combinatie c as).voldoetAanRij = false := by
  have hz : zonderFluitOfWhirl a = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h e he
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨h1, h2⟩ := this
    rcases hl with hl | hl
    · rw [h1] at hl; exact absurd hl (by decide)
    · rw [h2] at hl; exact absurd hl (by decide)
  have hr : a.voldoetAanRij = false := by
    simp only [Soort.fluitOfWhirlVerboden, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with ((h | h) | h) | h <;> simp [Artikel.voldoetAanRij, overigeEisen, h, hz]
  have hn (as : List Artikel) (ha : a ∈ as) : as.all Artikel.voldoetAanRij = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := List.all_eq_true.mp h a ha
    rw [hr] at this
    cases this
  exact ⟨hr, fun c as ha => by simp only [Geheel.voldoetAanRij, hn as ha, Bool.and_false, Bool.false_and],
    fun c as ha => by simp only [Geheel.voldoetAanRij, hn as ha, Bool.and_false, Bool.false_and]⟩

/-- Het verbod geldt niet voor al het vuurwerk. Een batterij enkelschotsbuizen met één gram fluit- of whirllading is niet meer
aangewezen; een fontein of grondtol met diezelfde lading nog wel, want bij die rijen is alleen een knallading verboden. -/
theorem art2_fluitOfWhirl_perSoort :
    let v (s : Soort) (fluit whirl : Gewicht) : Vuurwerk := ⟨.enkel (.los {
      soort := s, categorie := .f2, gewicht := gram 5
      eenheden := [{ gewicht := gram 5, fluitlading := fluit, whirllading := whirl }] }), {}⟩
    art2_aangewezen (v .batterijEnkelschotsbuizen 0 0) = true ∧ art2_aangewezen (v .mijn 0 0) = true ∧
      [Soort.batterijEnkelschotsbuizen, .mijn].all (fun s =>
        !art2_aangewezen (v s (gram 1) 0) && !art2_aangewezen (v s 0 (gram 1))) = true ∧
      [Soort.fontein, .grondtolF2].all (fun s =>
        art2_aangewezen (v s (gram 1) 0) && art2_aangewezen (v s 0 (gram 1))) = true := by decide

/-- Een sterretje van 20 gram mag in categorie F2, niet in F1. -/
example :
    art2_aangewezen ⟨.enkel (.los { soort := .sterretje, categorie := .f2, gewicht := gram 20 }), {}⟩
      = true ∧
    art2_aangewezen ⟨.enkel (.los { soort := .sterretje, categorie := .f1, gewicht := gram 20 }), {}⟩
      = false := by decide

end Wetgeving.RegelingAanwijzingConsumentenvuurwerk
