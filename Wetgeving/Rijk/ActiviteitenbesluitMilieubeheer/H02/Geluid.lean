import Basis.Verwijzing
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H01.Begrippen

/-!
# Activiteitenbesluit milieubeheer, art. 2.16b–2.21: geluidhinder

Bron: BWBR0022762, toestand 1 juli 2023 (`BWBR0022762_2023-07-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0022762/2023-12-31>

APV 4:2 en 4:3 zetten "de geluidsnormen als bedoeld in de artikelen 2.17, 2.17a, 2.19, 2.19a en 2.20"
bij festiviteiten opzij; APV 4:5 regelt onversterkte muziek (art. 2.18 lid 1 onder f en lid 5).
`geldendeNorm` geeft de grenswaarde in dB(A) voor een meetpunt en tijdstip.

Art. 2.19 staat niet in de geldende tekst: art. 2.19a lid 1 spreekt van "tot de inwerkingtreding van
artikel 2.19". Niet gemodelleerd: de gemeentelijke verordening voor agrarische gebieden (art. 2.17
lid 7–9), art. 2.18 lid 2–4 en 6–10, en art. 2.22.
-/

namespace Wetgeving.ActiviteitenbesluitMilieubeheer

/-! ## De tabellen van art. 2.17 -/

/-- `LArLT`: langtijdgemiddeld beoordelingsniveau; `LAmax`: maximaal geluidsniveau. -/
inductive Grootheid where
  | LArLT | LAmax
  deriving DecidableEq, Repr

/-- Welke tabel geldt. -/
inductive Regime where
  /-- Lid 1, tabel 2.17a. -/
  | algemeen
  /-- Lid 3, tabel 2.17c: inrichting op een bedrijventerrein, gevoelig object op dat terrein. -/
  | bedrijventerrein
  /-- Lid 4, tabel 2.17d. -/
  | tankstation
  /-- Lid 5, tabel 2.17e en 2.17f. -/
  | agrarisch
  /-- Lid 6, tabel 2.17g: glastuinbouwbedrijf in een glastuinbouwgebied. -/
  | glastuinbouw
  deriving DecidableEq, Repr

inductive Dagdeel where
  | dag | avond | nacht
  deriving DecidableEq, Repr

/-- De kolommen van de tabellen, in minuten na middernacht. Tabel 2.17d kent geen avond. -/
def Regime.dagdeel (r : Regime) (minuut : Nat) : Dagdeel :=
  let deel (dag avond nacht : Nat) : Dagdeel :=
    if dag * 60 ≤ minuut ∧ minuut < avond * 60 then .dag
    else if avond * 60 ≤ minuut ∧ minuut < nacht * 60 then .avond
    else .nacht
  match r with
  | .algemeen | .bedrijventerrein => deel 7 19 23
  | .tankstation => deel 7 21 21
  | .agrarisch | .glastuinbouw => deel 6 19 22

/-- De waarde per dagdeel. -/
def perDagdeel (dag avond nacht : Nat) : Dagdeel → Nat
  | .dag => dag
  | .avond => avond
  | .nacht => nacht

/-- Kolom "op de gevel van gevoelige gebouwen". -/
def tabelGevel (r : Regime) (g : Grootheid) (d : Dagdeel) : Nat :=
  match r, g with
  | .algemeen, .LArLT | .glastuinbouw, .LArLT | .tankstation, .LArLT => perDagdeel 50 45 40 d
  | .bedrijventerrein, .LArLT => perDagdeel 55 50 45 d
  | .agrarisch, .LArLT => perDagdeel 45 40 35 d
  | .bedrijventerrein, .LAmax => perDagdeel 75 70 65 d
  | _, .LAmax => perDagdeel 70 65 60 d

/-- Kolom "in in- en aanpandige gevoelige gebouwen"; tabel 2.17d heeft die niet. -/
def tabelInpandig (r : Regime) (g : Grootheid) (d : Dagdeel) : Option Nat :=
  match r, g with
  | .tankstation, _ => none
  | _, .LArLT => some (perDagdeel 35 30 25 d)
  | _, .LAmax => some (perDagdeel 55 50 45 d)

/-- Wanneer een ligplaats voor een woonschip is bestemd of aangewezen (lid 1 onder d en e). -/
inductive Ligplaats where
  /-- Bestemd op of na 1 juli 2012 en daarvoor niet in een verordening aangewezen. -/
  | nieuw
  /-- Bestemd vóór 1 juli 2012, of toen in een verordening aangewezen en vóór 1 juli 2022 bestemd. -/
  | bestaand
  /-- Geen van beide. -/
  | overig
  deriving DecidableEq, Repr

/-- Waar gemeten wordt. Dat een gebouw of terrein gevoelig is, volgt uit `art1_1_gevoeligGebouw` en
`art1_1_gevoeligTerrein`. -/
inductive Meetpunt where
  | gevel
  /-- Grens van een gevoelig terrein dat geen ligplaats voor een woonschip is. -/
  | terreingrens
  | ligplaats (l : Ligplaats)
  /-- In een in- of aanpandig gevoelig gebouw. `toestemming`: de gebruiker staat metingen toe;
  `gevoeligeRuimte`: geluidsgevoelige ruimte of verblijfsruimte. -/
  | inpandig (toestemming gevoeligeRuimte : Bool)
  /-- 50 meter van de grens van de inrichting (lid 2; lid 4 onder d). -/
  | vijftigMeter
  deriving DecidableEq, Repr

/-- Een meting van geluid door de inrichting. -/
structure Meting where
  regime : Regime := .algemeen
  grootheid : Grootheid
  meetpunt : Meetpunt
  minuut : Nat
  /-- Het gevoelige object ligt op een gezoneerd industrieterrein. -/
  objectOpGezoneerdTerrein : Bool := false
  /-- De inrichting ligt op een gezoneerd industrieterrein. -/
  inrichtingOpGezoneerdTerrein : Bool := false
  /-- Het geluid komt van laden of lossen (bij agrarische bedrijven ook van in- en uitrijdende
  trekkers en dergelijke, lid 5 onder c). -/
  ladenLossen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.17 lid 1–6: de grenswaarde in dB(A), of geen. -/
@[artikel "2.17"]
def art2_17_waarde (m : Meting) : Option Nat :=
  let d := m.regime.dagdeel m.minuut
  let gevel := tabelGevel m.regime m.grootheid d
  if m.grootheid == .LAmax && d == .dag && m.ladenLossen then none
  else match m.meetpunt with
    | .vijftigMeter =>
        if m.inrichtingOpGezoneerdTerrein && m.grootheid == .LArLT &&
            (m.regime == .algemeen || m.regime == .tankstation)
        then some gevel else none
    | p =>
      if m.objectOpGezoneerdTerrein then none
      else match p with
        | .gevel | .terreingrens => some gevel
        | .ligplaats .nieuw => some gevel
        | .ligplaats .bestaand => match m.regime with
            | .bedrijventerrein => some gevel
            | .tankstation => none
            | _ => some (gevel + 5)
        | .ligplaats .overig => if m.regime == .bedrijventerrein then some gevel else none
        | .inpandig toestemming ruimte =>
            if toestemming && ruimte then tabelInpandig m.regime m.grootheid d else none
        | .vijftigMeter => none

/-! ## Afwijkende waarden (art. 2.17a, 2.19a en 2.20) -/

/-- Meetpunten op de gevel of een terreingrens (art. 2.17a lid 1). -/
def Meetpunt.buiten : Meetpunt → Bool
  | .gevel | .terreingrens | .ligplaats _ => true
  | _ => false

/-- Meetpunten aan of in een gebouw (art. 2.17a lid 6: "op de gevel van onderscheidenlijk in"). -/
def Meetpunt.gebouw : Meetpunt → Bool
  | .gevel | .inpandig .. => true
  | _ => false

/-- Feiten over afwijkingen voor één inrichting en meetpunt. -/
structure Afwijking where
  /-- Art. 2.17a lid 1: tot art. 2.17 ging gelden, golden op grond van een voorschrift uit lid 3
  hogere waarden. -/
  hogereWaardenGolden : Bool := false
  /-- Art. 2.17a lid 2: lagere waarde uit een toen onherroepelijke milieuvergunning. -/
  lagereVergunning : Option Nat := none
  /-- Art. 2.17a lid 6 en 2.19a lid 4: oude horeca-, detailhandel- of woongebouwinrichting, en het
  gaat om (de gevel van) een dienst- of bedrijfswoning of een woning die deel uitmaakt van een
  inrichting. -/
  eigenWoningOudeInrichting : Bool := false
  /-- Art. 2.19a lid 2 en 3: aangewezen concentratiegebied voor horeca of detailhandel, met het
  referentieniveau dat er heerst. -/
  concentratiegebied : Option Nat := none
  /-- Art. 2.20 lid 1 en 6: waarde uit een maatwerkvoorschrift voor deze grootheid, dit meetpunt en
  dit tijdstip. -/
  maatwerk : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2.17 met 2.17a. -/
@[artikel "2.17a"]
def art2_17a_waarde (m : Meting) (a : Afwijking) : Option Nat :=
  if a.eigenWoningOudeInrichting && m.meetpunt.gebouw then none
  else (art2_17_waarde m).map fun w =>
    if m.meetpunt.buiten && (m.regime == .algemeen || m.regime == .glastuinbouw) then
      match a.lagereVergunning with
      | some v => min v w
      | none => if a.hogereWaardenGolden then w + 5 else w
    else w

/-- Tabel 2.19a: binnenwaarden in een concentratiegebied. -/
def tabel2_19a (g : Grootheid) (d : Dagdeel) : Nat :=
  match g with
  | .LArLT => perDagdeel 35 30 25 d
  | .LAmax => perDagdeel 55 50 45 d

/-- Art. 2.19a lid 2–4: in een concentratiegebied vervangt dit art. 2.17. Op de gevel is LAr,LT ten
hoogste de waarde van art. 2.17 of, als dat hoger is, het referentieniveau. Voor LAmax op de gevel
noemt lid 3 geen waarde. -/
@[artikel "2.19a"]
def art2_19a_waarde (m : Meting) (a : Afwijking) (referentieniveau : Nat) : Option Nat :=
  if a.eigenWoningOudeInrichting && m.meetpunt == .gevel then none
  else match m.meetpunt, m.grootheid with
    | .inpandig _ _, g => some (tabel2_19a g (Regime.algemeen.dagdeel m.minuut))
    | .gevel, .LArLT => (art2_17_waarde m).map (max · referentieniveau)
    | _, _ => none

/-- De norm uit art. 2.17, 2.17a, 2.19a en 2.20, zonder festiviteit. -/
def norm (m : Meting) (a : Afwijking) : Option Nat :=
  match a.maatwerk with
  | some w => some w
  | none => match a.concentratiegebied with
    | some ref => art2_19a_waarde m a ref
    | none => art2_17a_waarde m a

/-- Art. 2.20 lid 2 en 3: een hogere waarde dan de norm mag alleen als binnen gevoelige ruimten een
etmaalwaarde van ten hoogste 35 dB(A) is gewaarborgd, tenzij de gebruiker metingen weigert. -/
@[artikel "2.20"]
def art2_20_maatwerkToegestaan (zonder waarde etmaalwaardeBinnen : Nat) (metingGeweigerd : Bool) :
    Bool :=
  decide (waarde ≤ zonder) || metingGeweigerd || decide (etmaalwaardeBinnen ≤ 35)

/-! ## Buiten beschouwing (art. 2.18 lid 1 en 5) -/

/-- Geluid dat art. 2.18 lid 1 noemt. -/
inductive Geluidbron where
  /-- a: stemgeluid op een onverwarmd en onoverdekt terrein; `binnenterrein` telt wel mee. -/
  | stemgeluidTerrein (binnenterrein : Bool)
  /-- b. -/
  | stemgeluidSportRecreatie
  /-- c. -/
  | godsdienst
  /-- d en e. -/
  | militaireMuziek
  /-- f: `verordening`: de gemeente heeft er regels voor gesteld (lid 5 onder a). -/
  | onversterkteMuziek (verordening : Bool)
  /-- g: idem (lid 5 onder b). -/
  | traditioneelSchieten (verordening : Bool)
  /-- h en i. -/
  | kinderenSchoolOfOpvang
  /-- Al het andere, waaronder versterkte muziek. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 2.18 lid 1: het geluid telt niet mee voor de normen. "Tenzij en voor zover daarvoor bij
gemeentelijke verordening regels zijn gesteld" geldt bij f en g. -/
@[artikel "2.18" 1]
def art2_18_lid1_buitenBeschouwing : Geluidbron → Bool
  | .stemgeluidTerrein binnenterrein => !binnenterrein
  | .stemgeluidSportRecreatie | .godsdienst | .militaireMuziek | .kinderenSchoolOfOpvang => true
  | .onversterkteMuziek verordening | .traditioneelSchieten verordening => !verordening
  | .overig => false

/-- Art. 2.18 lid 5: de onderwerpen waarover de gemeente regels kan stellen. APV 4:5 gebruikt
onderdeel a. -/
@[artikel "2.18" 5]
def art2_18_lid5_verordeningMogelijk : Geluidbron → Bool
  | .onversterkteMuziek _ | .traditioneelSchieten _ => true
  | _ => false

/-! ## Festiviteiten (art. 2.21) -/

/-- Een dag of dagdeel met een festiviteit. -/
inductive Festiviteit where
  /-- Lid 1 onder a: bij of krachtens verordening aangewezen (APV 4:2). -/
  | aangewezen
  /-- Lid 1 onder b: andere festiviteit in de inrichting (APV 4:3). `volgnummer`: de hoeveelste dag of
  het hoeveelste dagdeel van het kalenderjaar; `maximum`: het aantal uit de verordening. -/
  | inInrichting (volgnummer maximum : Nat)
  deriving DecidableEq, Repr

/-- Art. 2.21 lid 1 onder b: de verordening mag ten hoogste twaalf dagen of dagdelen aanwijzen. -/
@[artikel "2.21" 1]
def art2_21_maximumGeldig (maximum : Nat) : Bool := decide (maximum ≤ 12)

/-- Art. 2.21 lid 1: de normen gelden niet, "voor zover de naleving van deze normen redelijkerwijs
niet kan worden gevergd" (open norm). -/
@[artikel "2.21" 1]
def art2_21_vrijgesteld (nalevingNietTeVergen : Bool) : Festiviteit → Bool
  | .aangewezen => nalevingNietTeVergen
  | .inInrichting n maximum =>
      nalevingNietTeVergen && art2_21_maximumGeldig maximum && decide (n ≤ maximum)

/-- Art. 2.21 lid 3: een festiviteit van hoogstens een etmaal die over middernacht loopt, telt als één
dag. Tijden in minuten sinds een vast nulpunt. -/
@[artikel "2.21" 3]
def art2_21_lid3_eenDag (van tot : Nat) : Bool := decide (van ≤ tot ∧ tot ≤ van + 1440)

/-- De situatie waarvoor een grenswaarde wordt gezocht. -/
structure Geluidsituatie where
  type : Option Inrichtingtype
  windturbine : Bool := false
  bron : Geluidbron := .overig
  meting : Meting
  afwijking : Afwijking := {}
  festiviteit : Option Festiviteit := none
  /-- Open norm van art. 2.21 lid 1. -/
  nalevingNietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.16b: de afdeling geldt voor inrichtingen type A en B, zonder windturbine. -/
@[artikel "2.16b"]
def art2_16b_reikwijdte (type : Option Inrichtingtype) (windturbine : Bool) : Bool :=
  (type == some .A || type == some .B) && !windturbine

/-- Koppelpunt voor `Wetgeving.APVNissewaard2020.H4.Regime.activiteitenbesluit`: de grenswaarde in dB(A), of `none` als
afdeling 2.8 op dat punt en tijdstip niets eist. -/
def geldendeNorm (s : Geluidsituatie) : Option Nat :=
  if !art2_16b_reikwijdte s.type s.windturbine || art2_18_lid1_buitenBeschouwing s.bron then none
  else match s.festiviteit with
    | some f => if art2_21_vrijgesteld s.nalevingNietTeVergen f then none
                else norm s.meting s.afwijking
    | none => norm s.meting s.afwijking

/-! ## Gevolgen -/

/-- Een café naast een woning, vrijdagavond 23.30 uur: 40 dB(A) op de gevel, 25 binnen. -/
example :
    let gevel : Meting := { grootheid := .LArLT, meetpunt := .gevel, minuut := 1410 }
    let binnen : Meting := { gevel with meetpunt := .inpandig true true }
    geldendeNorm { type := some .B, meting := gevel } = some 40 ∧
      geldendeNorm { type := some .B, meting := binnen } = some 25 := by
  decide

/-- In alle tabellen daalt de gevelwaarde van dag naar nacht. -/
theorem tabelGevel_daalt (r : Regime) (g : Grootheid) :
    tabelGevel r g .nacht < tabelGevel r g .avond ∧ tabelGevel r g .avond < tabelGevel r g .dag := by
  cases r <;> cases g <;> decide

/-- Zonder verordening telt onversterkte muziek niet mee; doordat APV 4:5 er regels voor stelt, wel. -/
theorem onversterkteMuziek_doorVerordening :
    art2_18_lid1_buitenBeschouwing (.onversterkteMuziek false) = true ∧
    art2_18_lid1_buitenBeschouwing (.onversterkteMuziek true) = false := ⟨rfl, rfl⟩

/-- Het maximum van tien uit APV 4:3 past binnen de twaalf van art. 2.21. -/
theorem tien_past : art2_21_maximumGeldig 10 = true := by decide

/-- **De APV gaat op één punt verder.** Als naleving van de normen redelijkerwijs wél gevergd kan
worden, stelt art. 2.21 niets vrij, ook niet op een aangewezen dag. APV 4:2 lid 1 en 4:3 lid 1 noemen
die voorwaarde niet. -/
theorem naleving_te_vergen_geenVrijstelling (f : Festiviteit) :
    art2_21_vrijgesteld false f = false := by cases f <;> rfl

/-- Buiten type A en B stelt de afdeling geen norm. -/
theorem typeC_geenNorm (s : Geluidsituatie) (h : s.type = some .C ∨ s.type = none) :
    geldendeNorm s = none := by
  rcases h with h | h <;> simp [geldendeNorm, art2_16b_reikwijdte, h]

end Wetgeving.ActiviteitenbesluitMilieubeheer
