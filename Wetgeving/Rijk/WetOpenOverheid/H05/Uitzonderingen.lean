import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet open overheid, art. 5.1 en 5.3: wanneer informatie niet openbaar wordt

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

Of een belang geraakt wordt en hoe zwaar het weegt, is een oordeel en dus invoer. De wet bepaalt per grond of er nog iets af te wegen
valt, en maakt uitzonderingen voor milieu-informatie.
-/

namespace Wetgeving.WetOpenOverheid

/-- Wat voor informatie het is. Emissiegegevens zijn ook milieu-informatie. -/
@[artikel "5.1" 6, artikel "5.1" 7]
inductive Informatiesoort where
  | gewoon
  /-- Milieu-informatie die niet over emissies gaat. -/
  | milieu
  /-- "milieu-informatie die betrekking heeft op emissies in het milieu" -/
  | emissies
  deriving DecidableEq, Repr

vereist WetMilieubeheer art "19.1a" voor Informatiesoort omdat "wat milieu-informatie is"

/-- De gronden om informatie niet openbaar te maken, voor zover het belang in geding is (art. 5.1 lid 1, 2 en 5). -/
@[artikel "5.1" 1, artikel "5.1" 2, artikel "5.1" 5]
inductive Uitzonderingsgrond where
  /-- Lid 1 onder a. -/
  | eenheidKroon
  /-- Lid 1 onder b. -/
  | veiligheidStaat
  /-- Lid 1 onder c. `ernstigGeschaad` telt alleen bij milieu-informatie (lid 6). -/
  | vertrouwelijkeBedrijfsgegevens (ernstigGeschaad : Bool)
  /-- Lid 1 onder d: bijzondere en strafrechtelijke persoonsgegevens, tenzij de betrokkene uitdrukkelijk toestemming gaf of ze kennelijk
  zelf openbaar maakte. -/
  | bijzonderePersoonsgegevens (toestemmingOfZelfOpenbaar : Bool)
  /-- Lid 1 onder e: wettelijke identificatienummers, "tenzij de verstrekking kennelijk geen inbreuk op de levenssfeer maakt". -/
  | identificatienummer (kennelijkGeenInbreuk : Bool)
  /-- Lid 2 onder a. -/
  | buitenlandseBetrekkingen
  /-- Lid 2 onder b. Bij milieu-informatie alleen voor "handelingen met een vertrouwelijk karakter". -/
  | economischeBelangen (vertrouwelijkeHandeling : Bool)
  /-- Lid 2 onder c. -/
  | opsporing
  /-- Lid 2 onder d. -/
  | toezicht
  /-- Lid 2 onder e. -/
  | levenssfeer
  /-- Lid 2 onder f. -/
  | andereBedrijfsgegevens
  /-- Lid 2 onder g. -/
  | milieubescherming
  /-- Lid 2 onder h. -/
  | beveiliging
  /-- Lid 2 onder i. -/
  | functionerenStaat
  /-- Lid 5: onevenredige benadeling van een ander belang, "in uitzonderlijke gevallen". -/
  | onevenredigeBenadeling (uitzonderlijkGeval : Bool)
  deriving DecidableEq, Repr

vereist UitvoeringswetAVG art "46" voor Uitzonderingsgrond omdat "lid 1 onder e: wettelijke identificatienummers"

/-- Het lid van art. 5.1 waarin de grond staat. -/
@[artikel "5.1" 1, artikel "5.1" 2, artikel "5.1" 5]
def Uitzonderingsgrond.lid : Uitzonderingsgrond → Nat
  | .eenheidKroon | .veiligheidStaat | .vertrouwelijkeBedrijfsgegevens _ | .bijzonderePersoonsgegevens _ | .identificatienummer _ => 1
  | .onevenredigeBenadeling _ => 5
  | _ => 2

/-- Art. 5.1 lid 1, 2 en 5 tot en met 7: mag openbaarmaking op deze grond achterwege blijven? `openbaarheidWeegtOp`: het belang van
openbaarheid weegt op tegen het andere belang.

Interpretatiekeuze: ook lid 6 geldt niet voor emissies. Lid 7 noemt alleen "het eerste en tweede lid"; `art5_1_lid7_letterlijk` volgt die
andere lezing. -/
@[artikel "5.1" 1, artikel "5.1" 2, artikel "5.1" 5, artikel "5.1" 6, artikel "5.1" 7]
def Uitzonderingsgrond.magWeigeren (g : Uitzonderingsgrond) (s : Informatiesoort) (openbaarheidWeegtOp : Bool) : Bool :=
  s != .emissies && match g with
    | .eenheidKroon | .veiligheidStaat => true
    | .vertrouwelijkeBedrijfsgegevens ernstig => s == .gewoon || (ernstig && !openbaarheidWeegtOp)
    | .bijzonderePersoonsgegevens toestemming => !toestemming
    | .identificatienummer geenInbreuk => !geenInbreuk
    | .economischeBelangen vertrouwelijk => (s == .gewoon || vertrouwelijk) && !openbaarheidWeegtOp
    | .onevenredigeBenadeling uitzonderlijk => s == .gewoon && uitzonderlijk && !openbaarheidWeegtOp
    | _ => !openbaarheidWeegtOp

/-- Art. 5.1: moet het bestuursorgaan op deze grond weigeren? In lid 1, 2 en 6 "blijft" openbaarmaking achterwege, in lid 5 "kan" dat. -/
@[artikel "5.1" 1, artikel "5.1" 2, artikel "5.1" 5]
def Uitzonderingsgrond.moetWeigeren (g : Uitzonderingsgrond) (s : Informatiesoort) (openbaarheidWeegtOp : Bool) : Bool :=
  g.magWeigeren s openbaarheidWeegtOp && g.lid != 5

/-- **Eén keer mag het bestuursorgaan zelf kiezen:** bij onevenredige benadeling in een uitzonderlijk geval (lid 5). Bij elke andere grond die opgaat,
moet het weigeren. -/
theorem art5_1_eigenKeuze (g : Uitzonderingsgrond) (s : Informatiesoort) (w : Bool) (hm : g.magWeigeren s w = true)
    (hn : g.moetWeigeren s w = false) : g = .onevenredigeBenadeling true ∧ s = .gewoon ∧ w = false := by
  cases g with
  | onevenredigeBenadeling u => cases u <;> cases s <;> cases w <;> revert hm <;> decide
  | _ => simp [Uitzonderingsgrond.moetWeigeren, Uitzonderingsgrond.lid, hm] at hn

/-- **Bij gewone informatie valt er op de gronden van lid 1 niets af te wegen.** Hoe groot het publieke belang ook is, het telt niet mee. -/
theorem art5_1_lid1_absoluut (g : Uitzonderingsgrond) (h : g.lid = 1) (w : Bool) :
    g.magWeigeren .gewoon w = g.magWeigeren .gewoon false := by cases g <;> cases w <;> simp_all [Uitzonderingsgrond.magWeigeren, Uitzonderingsgrond.lid]

/-- **Bij lid 2 en 5 wint openbaarheid zodra haar belang opweegt.** -/
theorem art5_1_lid2_5_relatief (g : Uitzonderingsgrond) (s : Informatiesoort) (h : g.lid ≠ 1) :
    g.magWeigeren s true = false := by cases g <;> cases s <;> simp_all [Uitzonderingsgrond.magWeigeren, Uitzonderingsgrond.lid]

/-- **Milieu-informatie is nooit geheimer dan andere informatie.** -/
theorem art5_1_milieuRuimer (g : Uitzonderingsgrond) (w : Bool) (h : g.magWeigeren .milieu w = true) :
    g.magWeigeren .gewoon w = true := by
  cases g <;> cases w <;> simp_all [Uitzonderingsgrond.magWeigeren]

/-- Drie gronden zijn bij milieu-informatie zwakker: twee door een extra eis, en lid 5 valt weg. -/
theorem art5_1_milieuVerschil (g : Uitzonderingsgrond) (w : Bool) (h : g.magWeigeren .milieu w ≠ g.magWeigeren .gewoon w) :
    (∃ e, g = .vertrouwelijkeBedrijfsgegevens e) ∨ g = .economischeBelangen false ∨ g = .onevenredigeBenadeling true := by
  cases g with
  | vertrouwelijkeBedrijfsgegevens e => exact .inl ⟨e, rfl⟩
  | economischeBelangen v | onevenredigeBenadeling v =>
    cases v <;> cases w <;> first | exact absurd rfl h | simp
  | _ => cases w <;> exact absurd rfl h

/-- Art. 5.1 lid 1 en 2, zonder de restgrond van lid 5. Andere wetten verwijzen vaak alleen hiernaar. -/
@[artikel "5.1" 1, artikel "5.1" 2]
def art5_1_lid1_2_genoemd (g : Uitzonderingsgrond) : Bool := g.lid == 1 || g.lid == 2

/-- **Een fabriek houdt milieu-informatie alleen geheim met ernstige schade én een afweging in haar voordeel** (lid 6). Bij gewone informatie volstaat dat
zij de gegevens vertrouwelijk gaf. -/
theorem art5_1_lid6_tweeEisen (e w : Bool) :
    ((Uitzonderingsgrond.vertrouwelijkeBedrijfsgegevens e).magWeigeren .milieu w = true ↔ e = true ∧ w = false) ∧
      (Uitzonderingsgrond.vertrouwelijkeBedrijfsgegevens e).magWeigeren .gewoon w = true := by cases e <;> cases w <;> decide

/-- Lid 7 naar de letter: alleen lid 1 en 2 vallen weg. Lid 5 geldt al niet voor milieu-informatie, maar lid 6 blijft dan staan. -/
@[artikel "5.1" 6, artikel "5.1" 7]
def art5_1_lid7_letterlijk (g : Uitzonderingsgrond) (s : Informatiesoort) (openbaarheidWeegtOp : Bool) : Bool :=
  if s == .emissies then
    match g with
    | .vertrouwelijkeBedrijfsgegevens ernstig => ernstig && !openbaarheidWeegtOp
    | _ => false
  else g.magWeigeren s openbaarheidWeegtOp

/-- **De twee lezingen van lid 7 verschillen in precies één geval:** vertrouwelijke bedrijfsgegevens over emissies, als openbaarmaking het
bedrijf ernstig schaadt en het belang van openbaarheid daar niet tegen opweegt. -/
theorem art5_1_lid7_verschil (g : Uitzonderingsgrond) (s : Informatiesoort) (w : Bool) :
    art5_1_lid7_letterlijk g s w ≠ g.magWeigeren s w ↔ g = .vertrouwelijkeBedrijfsgegevens true ∧ s = .emissies ∧ w = false := by
  cases g with
  | vertrouwelijkeBedrijfsgegevens e => cases e <;> cases s <;> cases w <;> decide
  | bijzonderePersoonsgegevens e | identificatienummer e | economischeBelangen e | onevenredigeBenadeling e =>
    cases e <;> cases s <;> cases w <;> decide
  | _ => cases s <;> cases w <;> decide

/-- Een belang dat in geding is, met de uitkomst van de afweging. -/
@[artikel "5.1"]
structure Belang where
  grond : Uitzonderingsgrond
  /-- Het belang van openbaarheid weegt op tegen dit belang (oordeel). Bij een absolute grond telt dit niet. -/
  openbaarheidWeegtOp : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.1: één grond die opgaat, is genoeg. -/
@[artikel "5.1" 1, artikel "5.1" 2, artikel "5.1" 5]
def art5_1_achterwege (s : Informatiesoort) (belangen : List Belang) : Bool :=
  belangen.any fun b => b.grond.magWeigeren s b.openbaarheidWeegtOp

/-- **Gegevens over uitstoot kunnen op geen enkele grond van art. 5.1 worden geweigerd.** -/
theorem art5_1_emissies (l : List Belang) : art5_1_achterwege .emissies l = false := by
  simp [art5_1_achterwege, Uitzonderingsgrond.magWeigeren]

/-- Wie weigert, heeft daar een grond voor. -/
theorem art5_1_nooitZonderGrond (s : Informatiesoort) : art5_1_achterwege s [] = false := rfl

/-! ## Motiveren (art. 5.1 lid 3 en 5, art. 5.3) -/

/-- Waarop een weigering steunt. -/
@[artikel "5.3"]
inductive Weigeringsreden where
  | grond (g : Uitzonderingsgrond)
  /-- Art. 5.2. -/
  | beleidsopvatting
  deriving DecidableEq, Repr

/-- Art. 5.1 lid 3: een afwijzing op grond van lid 2 heeft een uitdrukkelijke motivering. -/
@[artikel "5.1" 3]
def art5_1_lid3_uitdrukkelijk (g : Uitzonderingsgrond) : Bool := g.lid == 2

/-- Art. 5.1 lid 5, slot: wie weigert wegens onevenredige benadeling, mag voor dezelfde informatie niet ook een grond uit lid 1 of 2
gebruiken. -/
@[artikel "5.1" 5]
def art5_1_lid5_grondenInOrde (gronden : List Uitzonderingsgrond) : Bool :=
  !(gronden.any (·.lid == 5) && gronden.any (·.lid != 5))

/-- De restgrond is dus geen vangnet onder een andere grond, terwijl gronden uit lid 1 en 2 wel mogen worden gestapeld. -/
theorem art5_1_lid5_geenVangnet (g : Uitzonderingsgrond) (h : g.lid ≠ 5) :
    art5_1_lid5_grondenInOrde [g, .onevenredigeBenadeling true] = false ∧ art5_1_lid5_grondenInOrde [g, .levenssfeer] = true := by
  cases g <;> simp_all [art5_1_lid5_grondenInOrde, Uitzonderingsgrond.lid]

/-- Art. 5.3: moet het bestuursorgaan uitleggen waarom het belang ondanks het tijdsverloop zwaarder weegt? Dat geldt voor informatie "ouder
dan vijf jaar", geweigerd op grond van art. 5.1 lid 2 of 5 of art. 5.2. Interpretatiekeuze: de leeftijd wordt gemeten op de dag van de
beslissing; de wet noemt geen dag. -/
@[artikel "5.3"]
def art5_3_verzwaardeMotivering (datumInformatie beslissing : Dag) : Weigeringsreden → Bool
  | .grond g => decide (Kalender.jarenLater datumInformatie 5 < beslissing) && g.lid != 1
  | .beleidsopvatting => decide (Kalender.jarenLater datumInformatie 5 < beslissing)

/-- **Een absolute grond slijt niet.** Voor een staatsgeheim van veertig jaar oud vraagt art. 5.3 geen extra uitleg. -/
theorem art5_3_absoluutSlijtNiet (g : Uitzonderingsgrond) (h : g.lid = 1) (d b : Dag) :
    art5_3_verzwaardeMotivering d b (.grond g) = false := by simp [art5_3_verzwaardeMotivering, h]

/-- Voor oude informatie sluit art. 5.3 het gat in art. 5.1 lid 3: ook een weigering wegens onevenredige benadeling moet dan worden uitgelegd. -/
theorem art5_3_vultLid3Aan (g : Uitzonderingsgrond) (d b : Dag) (h : art5_3_verzwaardeMotivering d b (.grond g) = true)
    (hu : art5_1_lid3_uitdrukkelijk g = false) : ∃ u, g = .onevenredigeBenadeling u := by
  cases g <;> simp_all [art5_3_verzwaardeMotivering, art5_1_lid3_uitdrukkelijk, Uitzonderingsgrond.lid]

/-- Precies vijf jaar is nog niet "ouder dan vijf jaar"; een dag later wel. -/
theorem art5_3_vijfJaar :
    art5_3_verzwaardeMotivering (Datum.nr ⟨2021, 3, 1⟩) (Datum.nr ⟨2026, 3, 1⟩) .beleidsopvatting = false ∧
      art5_3_verzwaardeMotivering (Datum.nr ⟨2021, 3, 1⟩) (Datum.nr ⟨2026, 3, 2⟩) .beleidsopvatting = true := by decide +kernel

end Wetgeving.WetOpenOverheid
