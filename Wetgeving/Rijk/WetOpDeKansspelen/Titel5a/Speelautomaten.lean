import Basis.Verwijzing
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel
import Wetgeving.Rijk.Alcoholwet.H01.Begrippen
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester

/-!
# Wet op de kansspelen, titel Va: speelautomaten (art. 30, 30b, 30c, 30h)

Bron en peildatum: zie `Titel1/Kansspel`. Voor APV 2:38a (afdeling 7), 2:39 lid 2 en 2:40.
-/

namespace Wetgeving.WetOpDeKansspelen

/-! ## Art. 30: begrippen -/

/-- De feiten over een toestel. -/
structure Toestel where
  /-- Ingericht voor een spel dat bestaat uit een door de speler in werking gesteld mechanisch,
  elektrisch of elektronisch proces. -/
  spelproces : Bool
  /-- Het resultaat kan leiden tot (middellijke) uitkering van prijzen of premies, waaronder
  gratis verder spelen. -/
  uitkeringMogelijk : Bool
  /-- Het resultaat kan uitsluitend leiden tot langere speelduur of gratis spellen. -/
  alleenSpeelduurOfGratisSpel : Bool
  /-- Het proces is ook na het starten door de speler te beïnvloeden. -/
  beinvloedbaar : Bool
  /-- Verlenging hangt (vrijwel) geheel af van inzicht en behendigheid. -/
  vrijwelGeheelBehendigheid : Bool
  deriving DecidableEq, Repr

/-- Art. 30 onder a. -/
@[artikel "30"]
def art30_a_speelautomaat (t : Toestel) : Bool := t.spelproces && t.uitkeringMogelijk

/-- Art. 30 onder b. -/
@[artikel "30"]
def art30_b_behendigheidsautomaat (t : Toestel) : Bool :=
  art30_a_speelautomaat t && t.alleenSpeelduurOfGratisSpel && t.beinvloedbaar &&
    t.vrijwelGeheelBehendigheid

/-- Art. 30 onder c: een speelautomaat die geen behendigheidsautomaat is. -/
@[artikel "30"]
def art30_c_kansspelautomaat (t : Toestel) : Bool :=
  art30_a_speelautomaat t && !art30_b_behendigheidsautomaat t

/-- De feiten over een horecagelegenheid voor art. 30 onder d en e. -/
structure Horeca where
  ruimte : Alcoholwet.Ruimte
  /-- Het horecabedrijf wordt rechtmatig uitgeoefend (met Alcoholwetvergunning). -/
  rechtmatig : Bool
  /-- Onder d 1°: café- en restaurantbezoek staat op zichzelf, zonder andere activiteiten van
  zelfstandige betekenis. -/
  bezoekStaatOpZichzelf : Bool
  /-- Onder d 2°: in belangrijke mate gericht op personen van 18 jaar en ouder. -/
  gerichtOp18Plus : Bool
  deriving DecidableEq, Repr

/-- Inrichting van de Alcoholwet waarin rechtmatig het horecabedrijf wordt uitgeoefend. -/
def Horeca.rechtmatigeInrichting (h : Horeca) : Bool :=
  Alcoholwet.art1_inrichting h.ruimte && Alcoholwet.art1_horecabedrijf h.ruimte.verstrekkingen &&
    h.rechtmatig

/-- Art. 30 onder d: hoogdrempelige inrichting. -/
@[artikel "30"]
def art30_d_hoogdrempelig (h : Horeca) : Bool :=
  h.rechtmatigeInrichting && h.bezoekStaatOpZichzelf && h.gerichtOp18Plus

/-- Art. 30 onder e: laagdrempelige inrichting. -/
@[artikel "30"]
def art30_e_laagdrempelig (h : Horeca) : Bool :=
  h.rechtmatigeInrichting && !art30_d_hoogdrempelig h

/-- Zonder rechtmatig horecabedrijf met alcohol is een inrichting geen van beide. APV 2:40 zegt dan
niets; het verbod van art. 30b geldt wel. -/
theorem art30_geenVanBeide (h : Horeca) (hr : h.rechtmatigeInrichting = false) :
    art30_d_hoogdrempelig h = false ∧ art30_e_laagdrempelig h = false := by
  simp [art30_d_hoogdrempelig, art30_e_laagdrempelig, hr]

/-! ## Art. 30b en 30c: aanwezigheidsvergunning en aantallen -/

/-- De plaats waar kansspelautomaten aanwezig zijn. -/
inductive Plaats where
  /-- 30b lid 1 onder a: op of aan de openbare weg. -/
  | openbareWeg
  /-- Onder b, met de horecafeiten als het een horecagelegenheid is. -/
  | publiekToegankelijk (horeca : Option Horeca)
  /-- Onder b en 30c lid 1 onder b: speelautomatenhal waarvan het houden krachtens een
  burgemeestersvergunning bij gemeentelijke verordening is toegestaan. -/
  | speelautomatenhal (toegestaanBijVerordening : Bool)
  /-- Onder c: niet publiek toegankelijke inrichting; vergunningplichtig horecabedrijf (1°) of
  horeca- of logiesbedrijf (2°). -/
  | besloten (onder1of2 : Bool)
  deriving DecidableEq, Repr

/-- Art. 30b lid 1 (met lid 2): een vergunning van de burgemeester is vereist. -/
@[artikel "30b" 1]
def art30b_vergunningVereist (p : Plaats) (alleenVoorHandel : Bool) : Bool :=
  match p with
  | .openbareWeg => true
  | .publiekToegankelijk _ | .speelautomatenhal _ => !alleenVoorHandel
  | .besloten b => b

@[artikel "30b"]
def art30b_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- Art. 30c lid 1: waarvoor de vergunning kan worden verleend. -/
@[artikel "30c" 1]
def art30c_lid1_verleenbaar : Plaats → Bool
  | .publiekToegankelijk h => h.any art30_d_hoogdrempelig
  | .speelautomatenhal t => t
  | _ => false

/-- Waar een vergunning kan worden verleend, is zij ook verplicht, tenzij de automaten er alleen voor de handel staan. -/
theorem art30c_verleenbaar_dusVereist (p : Plaats) (h : art30c_lid1_verleenbaar p = true) :
    art30b_vergunningVereist p false = true ∧ art30b_vergunningVereist p true = false := by
  cases p <;> simp_all [art30c_lid1_verleenbaar, art30b_vergunningVereist]

/-- Art. 30c lid 2: het aantal waarvoor vergunning kan worden verleend. Voor een hoogdrempelige
inrichting is dat twee; voor een hal bepaalt de verordening het (`halMaximum`). -/
@[artikel "30c" 2]
def art30c_lid2_aantal (halMaximum : Nat) (p : Plaats) : Nat :=
  if art30c_lid1_verleenbaar p then
    match p with
    | .speelautomatenhal _ => halMaximum
    | _ => 2
  else 0

/-- **Koppelpunt APV 2:40**: twee automaten in een hoogdrempelige inrichting, geen in een
laagdrempelige. De APV-norm volgt precies uit art. 30c. -/
theorem art30c_aantal_per_inrichting (n : Nat) (h : Horeca) :
    (art30_d_hoogdrempelig h = true → art30c_lid2_aantal n (.publiekToegankelijk (some h)) = 2) ∧
    (art30_e_laagdrempelig h = true → art30c_lid2_aantal n (.publiekToegankelijk (some h)) = 0) := by
  constructor
  · intro hd; simp [art30c_lid2_aantal, art30c_lid1_verleenbaar, hd]
  · intro he
    have hd : art30_d_hoogdrempelig h = false := by
      simp only [art30_e_laagdrempelig, Bool.and_eq_true, Bool.not_eq_true'] at he
      exact he.2
    simp [art30c_lid2_aantal, art30c_lid1_verleenbaar, hd]

/-- Art. 30c lid 4: een horecalokaliteit binnen een laagdrempelige inrichting geldt als
hoogdrempelig, als zij zelf aan art. 30 onder d voldoet en de overige ruimten bereikbaar zijn
zonder haar te betreden. -/
@[artikel "30c" 4]
def art30c_lid4_alsHoogdrempelig (lokaliteit : Horeca) (binnenLaagdrempelige : Bool)
    (overigeRuimtenLosBereikbaar : Bool) : Bool :=
  binnenLaagdrempelige && Alcoholwet.art1_horecalokaliteit lokaliteit.ruimte &&
    lokaliteit.rechtmatig && lokaliteit.bezoekStaatOpZichzelf && lokaliteit.gerichtOp18Plus &&
    overigeRuimtenLosBereikbaar

/-! ## Koppelpunt APV 2:39 lid 2 -/

/-- Wat in een speelgelegenheid wordt aangeboden. -/
inductive Aanbod where
  | spel (g : Gelegenheid)
  /-- Een toestel; het exploiteren ervan (art. 30h) is bedrijfsmatig gebruik als eigenaar. -/
  | toestel (t : Toestel)
  deriving DecidableEq, Repr

/-- De wet voorziet in dit onderdeel: een kansspel van art. 1, of een speelautomaat (art. 30h:
exploitatie; art. 30b: aanwezigheid). -/
def Aanbod.voorziet : Aanbod → Bool
  | .spel g => art1_voorziet g
  | .toestel t => art30_a_speelautomaat t

/-- **Koppelpunt APV 2:39 lid 2**: de Wet op de kansspelen voorziet in de situatie. Biedt de
speelgelegenheid ook iets aan dat de wet niet regelt, dan geldt het APV-verbod daarvoor nog. -/
def speelgelegenheid_voorziet (aanbod : List Aanbod) : Bool :=
  !aanbod.isEmpty && aanbod.all Aanbod.voorziet

/-- Voor APV 2:39 blijven spelen over waarin de deelnemers overwegende invloed hebben en die geen
speelautomaat zijn. -/
theorem behendigheidsspel_nietVoorzien (g : Gelegenheid) (h : g.overwegendeInvloed = true)
    (rest : List Aanbod) : speelgelegenheid_voorziet (.spel g :: rest) = false := by
  simp [speelgelegenheid_voorziet, Aanbod.voorziet, art1_voorziet, art1_kansspel, h]

end Wetgeving.WetOpDeKansspelen
