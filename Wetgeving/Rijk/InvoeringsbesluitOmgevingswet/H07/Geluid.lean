import Basis.Kalender
import Basis.Verwijzing
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Activiteit

/-!
# Bruidsschat, § 22.3.4 (geluid) en § 22.3.22 (sportverlichting)

Stb. 2020, 400, art. 22.54, 22.62, 22.63, 22.67, 22.70, 22.73 en 22.239, met de wijzigingen van
Stb. 2020, 557 (tabel 22.3.2: 65 dB(A) in de nacht) en Stb. 2022, 172. Voor APV 4:2–4:5.
Niet uitgewerkt: tankstations, agrarische activiteiten, windturbines en schietbanen
(art. 22.64–22.66 en § 22.3.4.3–22.3.4.4), verplaatsbare mijnbouwwerken en spoorwegemplacementen
(art. 22.54 lid 3) en de overgangsregels van art. 22.55.
-/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

/-- De perioden van de tabellen 22.3.1–22.3.3. -/
inductive Periode where
  /-- 07.00–19.00 uur. -/
  | dag
  /-- 19.00–23.00 uur. -/
  | avond
  /-- 23.00–07.00 uur. -/
  | nacht
  deriving DecidableEq, Repr

/-- De periode bij een minuut van de dag. -/
def periodeVan (minuut : Nat) : Periode :=
  if 7 * 60 ≤ minuut ∧ minuut < 19 * 60 then .dag
  else if 19 * 60 ≤ minuut ∧ minuut < 23 * 60 then .avond
  else .nacht

/-- De grootheid: het langtijdgemiddelde beoordelingsniveau of het maximale geluidniveau. -/
inductive Grootheid where
  | LArLT | LAmax
  deriving DecidableEq, Repr

/-- Waar de waarde geldt (art. 22.57 en 22.63 leden 1–3). -/
inductive Meetplaats where
  /-- Lid 1, tabel 22.3.1: op de gevel van een geluidgevoelig gebouw. -/
  | gevel
  /-- Lid 2, tabel 22.3.2: gevel van een gebouw op een Activiteitenbesluit-bedrijventerrein, bij een
  activiteit op dat terrein. -/
  | gevelBedrijventerrein
  /-- Lid 3, tabel 22.3.3: geluidgevoelige ruimte in een in- of aanpandig gebouw. -/
  | binnenInOfAanpandig
  deriving DecidableEq, Repr

/-- Art. 22.63 lid 1, tabel 22.3.1, in dB(A). -/
@[artikel "22.63" 1]
def art22_63_lid1_waarde : Grootheid → Periode → Nat
  | .LArLT, .dag => 50
  | .LArLT, .avond => 45
  | .LArLT, .nacht => 40
  | .LAmax, .dag => 70
  | .LAmax, .avond => 65
  | .LAmax, .nacht => 60

/-- Art. 22.63 leden 1–3: de waarden in dB(A). Tabel 22.3.2 ligt steeds 5 dB hoger dan tabel 22.3.1,
tabel 22.3.3 steeds 15 dB lager. -/
@[artikel "22.63"]
def art22_63_waarde : Meetplaats → Grootheid → Periode → Nat
  | .gevel, g, p => art22_63_lid1_waarde g p
  | .gevelBedrijventerrein, g, p => art22_63_lid1_waarde g p + 5
  | .binnenInOfAanpandig, g, p => art22_63_lid1_waarde g p - 15

/-- Art. 22.63 lid 2, tabel 22.3.2 (nacht na Stb. 2020, 557) en lid 3, tabel 22.3.3, voluit. -/
example : (art22_63_waarde .gevelBedrijventerrein .LArLT .dag,
    art22_63_waarde .gevelBedrijventerrein .LArLT .avond,
    art22_63_waarde .gevelBedrijventerrein .LArLT .nacht) = (55, 50, 45) ∧
    (art22_63_waarde .gevelBedrijventerrein .LAmax .dag,
    art22_63_waarde .gevelBedrijventerrein .LAmax .avond,
    art22_63_waarde .gevelBedrijventerrein .LAmax .nacht) = (75, 70, 65) ∧
    (art22_63_waarde .binnenInOfAanpandig .LArLT .dag,
    art22_63_waarde .binnenInOfAanpandig .LArLT .avond,
    art22_63_waarde .binnenInOfAanpandig .LArLT .nacht) = (35, 30, 25) ∧
    (art22_63_waarde .binnenInOfAanpandig .LAmax .dag,
    art22_63_waarde .binnenInOfAanpandig .LAmax .avond,
    art22_63_waarde .binnenInOfAanpandig .LAmax .nacht) = (55, 50, 45) := by decide

/-- Art. 22.70 lid 1: geluid dat bij het bepalen van de niveaus buiten beschouwing blijft, voor
zover van belang voor de APV. -/
@[artikel "22.70" 1]
inductive Geluidbron where
  /-- Onder a. -/
  | hulpverlening
  /-- Onder b en c: stemgeluid buiten (niet op een binnenterrein), of van bezoekers bij sport en
  recreatie. -/
  | stemgeluidBuiten
  /-- Onder d en e: kinderen bij school of kinderopvang. -/
  | kinderen
  /-- Onder f: oproepen tot en houden van godsdienstige bijeenkomsten. -/
  | godsdienst
  /-- Onder i: onversterkte muziek. -/
  | onversterkteMuziek
  | andere
  deriving DecidableEq, Repr

/-- Art. 22.70 lid 1: blijft het geluid buiten beschouwing? Onversterkte muziek alleen "behalve voor
zover daarvoor bij gemeentelijke verordening regels zijn gesteld". -/
@[artikel "22.70" 1]
def art22_70_buitenBeschouwing (verordeningRegeltOnversterkt : Bool) : Geluidbron → Bool
  | .andere => false
  | .onversterkteMuziek => !verordeningRegeltOnversterkt
  | _ => true

/-- APV 4:5 regelt onversterkte muziek. Daardoor telt zij in Nissewaard mee; zonder APV 4:5 niet. -/
theorem art22_70_lid1i_door_verordening :
    art22_70_buitenBeschouwing true .onversterkteMuziek = false ∧
    art22_70_buitenBeschouwing false .onversterkteMuziek = true := by decide

/-- Art. 22.70 lid 2 en 3: geluid dat alleen voor het maximale geluidniveau (LAmax) wegvalt. -/
@[artikel "22.70" 2]
inductive Piekbron where
  /-- Lid 2 onder a: komen en gaan van bezoekers bij een activiteit met horeca, sport of recreatie als
  kern. -/
  | bezoekersHorecaSportRecreatie
  /-- Lid 2 onder b: sport in de open lucht en wat daarmee nauw verband houdt. -/
  | sportOpenLucht
  /-- Lid 3: aandrijfgeluid van motorvoertuigen bij laden en lossen. `nietTeVoorkomen`: de waarde is
  niet te bereiken door maatregelen; `op7_5m`: niveau in dB(A) op 7,5 m van het motorvoertuig. -/
  | aandrijfgeluidLadenLossen (nietTeVoorkomen : Bool) (op7_5m : Nat)
  deriving DecidableEq, Repr

/-- Art. 22.70 lid 2 (altijd) en lid 3 (alleen tussen 23.00 en 7.00 uur). -/
@[artikel "22.70" 2]
def art22_70_piekTeltNiet (p : Periode) : Piekbron → Bool
  | .bezoekersHorecaSportRecreatie | .sportOpenLucht => true
  | .aandrijfgeluidLadenLossen nietTeVoorkomen op7_5m =>
      p == .nacht && nietTeVoorkomen && decide (op7_5m ≤ 65)

/-- Een geluidmeting bij een geluidgevoelig gebouw. -/
structure Geluid where
  /-- Art. 22.54 lid 1 (na Stb. 2022, 172: "dat is toegelaten"): het geluidgevoelige gebouw is
  toegelaten op grond van een omgevingsplan of een omgevingsvergunning voor een
  omgevingsplanactiviteit. -/
  gebouwToegelaten : Bool := true
  /-- Art. 22.54 lid 2: gezoneerd industrieterrein, tijdelijk gebouw of niet-geluidgevoelige gevel. Tel hier ook mee wat de Vangnetregeling
  Omgevingswet uitzondert: een "dove gevel" of een gevel waarvoor van de geluidnormen is afgeweken (art. 2.3a), een woning die alleen voor mantelzorg
  is toegelaten (art. 2.3b) en het geluid van een hoogspanningsleiding (art. 2.4). -/
  uitgezonderdGebouw : Bool := false
  bron : Geluidbron := .andere
  meetplaats : Meetplaats
  grootheid : Grootheid
  periode : Periode
  niveau : Nat
  /-- Art. 22.63 lid 4: het geluid komt van laden en lossen. -/
  ladenEnLossen : Bool := false
  /-- Art. 22.70 lid 2 en 3. -/
  piekbron : Option Piekbron := none
  deriving DecidableEq, Repr

/-- Art. 22.67 lid 1: in een bij verordening aangewezen horeca- of winkelconcentratiegebied gelden de
waarden van die verordening. -/
@[artikel "22.67" 1]
abbrev Verordeningswaarden := Meetplaats → Grootheid → Periode → Nat

/-- Art. 22.63 en 22.67: de waarde die geldt. -/
@[artikel "22.67"]
def art22_67_geldendeWaarde (verordening : Option Verordeningswaarden) (g : Geluid) : Nat :=
  verordening.elim (art22_63_waarde g.meetplaats g.grootheid g.periode)
    (fun w => w g.meetplaats g.grootheid g.periode)

/-- Art. 22.73 lid 1: festiviteiten waarvoor de waarden niet gelden. -/
@[artikel "22.73" 1]
inductive Festiviteit where
  /-- Onder a: bij of krachtens gemeentelijke verordening aangewezen (APV 4:2). `inGebied`: de
  aanwijzing geldt op deze plaats. -/
  | aangewezen (inGebied : Bool)
  /-- Onder b: andere festiviteit op de locatie zelf (APV 4:3). `dagInJaar`: de hoeveelste dag of
  dagdeel dit kalenderjaar; `maximumVerordening`: het aantal dat de verordening toestaat. -/
  | eigen (dagInJaar maximumVerordening : Nat)
  deriving DecidableEq, Repr

/-- Art. 22.73 lid 1: hooguit twaalf dagen of dagdelen, ook als de verordening er meer toestaat. -/
@[artikel "22.73" 1]
def art22_73_waardenGeldenNiet (nalevingRedelijkerwijsTeVergen : Bool) : Option Festiviteit → Bool
  | none => false
  | some (.aangewezen inGebied) => inGebied && !nalevingRedelijkerwijsTeVergen
  | some (.eigen n maximum) =>
      decide (n ≤ maximum) && decide (n ≤ 12) && !nalevingRedelijkerwijsTeVergen

/-- Art. 22.54 lid 4: detailhandel valt alleen onder § 22.3.4 met elektromotoren van samen meer dan
1,5 kW of een stookinstallatie van meer dan 130 kW. -/
@[artikel "22.54" 4]
def art22_54_lid4_binnenBereik (a : Activiteitfeiten) : Bool :=
  a.detailhandel.all fun d => decide (1500 < d.elektromotorenWatt ∨ 130 < d.stookinstallatieKw)

/-- § 22.3.4 stelt geluidwaarden aan de activiteit (los van overschrijding). -/
def par22_3_4_regelt (a : Activiteitfeiten) : Bool :=
  art22_41_vanToepassing a && art22_54_lid4_binnenBereik a

/-- § 22.3.4.2: het geluid overschrijdt een geldende waarde. -/
@[artikel "22.63"]
def art22_63_overtreding (a : Activiteitfeiten) (verordeningRegeltOnversterkt : Bool)
    (verordening : Option Verordeningswaarden) (festiviteit : Option Festiviteit)
    (nalevingTeVergen : Bool) (g : Geluid) : Bool :=
  par22_3_4_regelt a && g.gebouwToegelaten && !g.uitgezonderdGebouw &&
    !art22_70_buitenBeschouwing verordeningRegeltOnversterkt g.bron &&
    !(g.ladenEnLossen && g.grootheid == .LAmax && g.periode == .dag) &&
    !(g.grootheid == .LAmax && g.piekbron.any (art22_70_piekTeltNiet g.periode)) &&
    !art22_73_waardenGeldenNiet nalevingTeVergen festiviteit &&
    decide (art22_67_geldendeWaarde verordening g < g.niveau)

/-- APV 4:3 lid 1 staat tien incidentele festiviteiten toe. Dat past binnen de twaalf van
art. 22.73: alle tien schorsen de waarden, de elfde niet. -/
theorem art22_73_tien_dagen (n : Nat) :
    art22_73_waardenGeldenNiet false (some (.eigen n 10)) = decide (n ≤ 10) := by
  simp only [art22_73_waardenGeldenNiet, Bool.not_false, Bool.and_true]
  by_cases h : n ≤ 10 <;> simp [h] <;> omega

/-- Een café met 60 dB(A) op de gevel om 22.00 uur overtreedt art. 22.63; op een krachtens APV 4:2
aangewezen festiviteit niet. -/
theorem art22_63_cafe_en_festiviteit :
    let cafe : Activiteitfeiten := { plaats := .bouwwerk, milieubelastend := true }
    let g : Geluid := { meetplaats := .gevel, grootheid := .LArLT, periode := .avond, niveau := 60 }
    art22_63_overtreding cafe true none none false g = true ∧
    art22_63_overtreding cafe true none (some (.aangewezen true)) false g = false := by decide

/-- Art. 22.70 lid 2: vertrekkende cafébezoekers tellen 's nachts niet mee voor het maximale
geluidniveau, wel voor het langtijdgemiddelde. -/
theorem art22_70_vertrekkendeBezoekers :
    let cafe : Activiteitfeiten := { plaats := .bouwwerk, milieubelastend := true }
    let g : Geluid := { meetplaats := .gevel, grootheid := .LAmax, periode := .nacht, niveau := 75,
                        piekbron := some .bezoekersHorecaSportRecreatie }
    art22_63_overtreding cafe true none none true g = false ∧
    art22_63_overtreding cafe true none none true { g with piekbron := none } = true ∧
    art22_63_overtreding cafe true none none true { g with grootheid := .LArLT } = true := by decide

/-- Art. 22.54 lid 4: aan een winkel zonder zware installaties stelt § 22.3.4 geen waarden. -/
theorem art22_54_winkel (a : Activiteitfeiten) (h : a.detailhandel = some {}) :
    par22_3_4_regelt a = false := by
  simp [par22_3_4_regelt, art22_54_lid4_binnenBereik, h]

/-! ## Sportverlichting (art. 22.237–22.239) -/

/-- Feiten over verlichting bij buitensport. -/
structure Sportverlichting where
  /-- Art. 22.237: gelegenheid voor sport in de buitenlucht met terreinverlichting. -/
  buitensportMetTerreinverlichting : Bool := true
  aan : Bool
  minuut : Nat
  sportOfOnderhoud : Bool
  /-- Lid 2 onder a en b. -/
  festiviteit : Option Festiviteit := none
  /-- Lid 2 onder c: door het college aangewezen andere activiteit; de hoeveelste dag dit jaar,
  samen met de andere dagen van dit artikel. -/
  aangewezenActiviteit : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 22.239 lid 2 (onder b na Stb. 2022, 172: ten hoogste twaalf dagen). -/
@[artikel "22.239" 2]
def art22_239_lid2_uitzondering (s : Sportverlichting) : Bool :=
  (match s.festiviteit with
   | none => false
   | some (.aangewezen inGebied) => inGebied
   | some (.eigen n maximum) => decide (n ≤ maximum) && decide (n ≤ 12)) ||
  s.aangewezenActiviteit.any (fun n => decide (n ≤ 12))

/-- Art. 22.239 lid 1: de verlichting moet uit zijn tussen 23.00 en 07.00 uur en als er niet wordt
gesport of onderhouden. -/
@[artikel "22.239" 1]
def art22_239_overtreding (s : Sportverlichting) : Bool :=
  s.buitensportMetTerreinverlichting && s.aan &&
    (periodeVan s.minuut == .nacht || !s.sportOfOnderhoud) && !art22_239_lid2_uitzondering s

/-- Sportlicht om 23.30 uur mag alleen op een festiviteit, zoals die van APV 4:2 lid 2 of 4:3 lid 2. -/
theorem art22_239_na_elven :
    let s : Sportverlichting := { aan := true, minuut := 23 * 60 + 30, sportOfOnderhoud := true }
    art22_239_overtreding s = true ∧
    art22_239_overtreding { s with festiviteit := some (.eigen 3 10) } = false ∧
    art22_239_overtreding { s with minuut := 22 * 60 } = false := by decide

/-! ## Invoeringsbesluit art. 8.2.2 -/

/-- Bepalingen van het Activiteitenbesluit milieubeheer waarop een gemeentelijke verordening kon
berusten. -/
inductive Activiteitenbesluitgrond where
  /-- Art. 2.17 lid 7, 2.17a lid 5 en 2.19a lid 2: andere geluidwaarden. -/
  | geluidwaarden
  /-- Art. 2.18 lid 5: onversterkte muziek (APV 4:5). -/
  | onversterkteMuziek
  /-- Art. 2.21 leden 1 en 2: festiviteiten (APV 4:2 en 4:3). -/
  | festiviteiten
  /-- Art. 3.63 lid 5: niet nader uitgewerkt. -/
  | art3_63
  /-- Art. 3.148 lid 2: sportverlichting (APV 4:2 lid 2 en 4:3 lid 2). -/
  | sportverlichting
  | andere
  deriving DecidableEq, Repr

/-- Art. 8.2.2: een verordening op een van deze gronden die van kracht was, blijft gelden tot een bij
koninklijk besluit te bepalen tijdstip. Daarop rust de voortgezette werking van APV 4:2–4:5. -/
@[artikel "8.2.2"]
def art8_2_2_blijftGelden (g : Activiteitenbesluitgrond) (vanKracht tijdstipVerstreken : Bool) :
    Bool :=
  g != .andere && vanKracht && !tijdstipVerstreken

/-- Art. 8.2.2: het tijdstip is 1 januari 2032 (Stb. 2023, 267). -/
@[artikel "8.2.2"]
def art8_2_2_tijdstip : Datum := ⟨2032, 1, 1⟩

/-- **De festiviteiten van APV 4:2 en 4:3 steunen hier nog op tot en met 31 december 2031.** Daarna moeten zij in het omgevingsplan staan. -/
theorem art8_2_2_laatsteDag (g : Activiteitenbesluitgrond) (h : g ≠ .andere) (nu : Datum) :
    art8_2_2_blijftGelden g true (decide (art8_2_2_tijdstip.nr ≤ nu.nr)) = decide (nu.nr < art8_2_2_tijdstip.nr) := by
  by_cases hn : nu.nr < art8_2_2_tijdstip.nr
  · simp [art8_2_2_blijftGelden, h, hn, Nat.not_le.2 hn]
  · simp [art8_2_2_blijftGelden, hn, Nat.not_lt.1 hn]

/-- Op 31 december 2031 geldt zo'n verordening nog, op nieuwjaarsdag 2032 niet meer. -/
theorem art8_2_2_nieuwjaar2032 :
    [(⟨2031, 12, 31⟩ : Datum), ⟨2032, 1, 1⟩].map (fun d => art8_2_2_blijftGelden .festiviteiten true (decide (art8_2_2_tijdstip.nr ≤ d.nr))) =
      [true, false] := by decide +kernel

end Wetgeving.InvoeringsbesluitOmgevingswet
