import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.Grondwet.H04.Colleges

/-!
# Grondwet, hoofdstuk 5 § 1 (art. 81–89): wetten en andere voorschriften

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De wetsprocedure is een automaat: `stap` zegt wat een handeling met een voorstel doet, en geeft `none` als de handeling in die
fase niet mag. `wet_vereist` bewijst dat geen enkele weg om de Eerste Kamer of de bekrachtiging heen leidt.
-/

namespace Wetgeving.Grondwet

/-! ## Art. 82 lid 2: de verenigde vergadering -/

/-- De wetsvoorstellen die hoofdstuk 2 aan de verenigde vergadering opdraagt. -/
@[artikel "82" 2]
inductive VerenigdVoorstel where
  /-- Toestemming voor een huwelijk (art. 28 lid 3). -/
  | huwelijk
  /-- Uitsluiting van de erfopvolging (art. 29). -/
  | uitsluiting
  /-- Benoeming van een opvolger (art. 30 lid 1). -/
  | benoemingOpvolger
  /-- Ouderlijk gezag en voogdij (art. 34). -/
  | gezagEnVoogdij
  /-- De Koning is weer in staat (art. 35 lid 3). -/
  | weerInStaat
  /-- Toezicht over de persoon van de Koning (art. 35 lid 4). -/
  | toezichtPersoon
  /-- Neerleggen en hervatten (art. 36). -/
  | neerleggenOfHervatten
  /-- Benoeming van de regent (art. 37 lid 2). -/
  | benoemingRegent
  /-- Regels over het regentschap (art. 37 lid 4). -/
  | regentschap
  deriving DecidableEq, Repr

/-- Art. 29 lid 2, 30 lid 1 en 36: het voorstel wordt "door of vanwege de Koning" (art. 36: "hem") ingediend. -/
@[artikel "29" 2, artikel "30" 1, artikel "36"]
def alleenKoning : VerenigdVoorstel → Bool
  | .uitsluiting | .benoemingOpvolger | .neerleggenOfHervatten => true
  | _ => false

/-- Wie een wetsvoorstel indient. -/
@[artikel "82"]
inductive Indiener where
  | koning | tweedeKamer | verenigdeVergadering | eersteKamer
  deriving DecidableEq, Repr

/-- Art. 82 lid 1 en 2: wie een voorstel kan indienen. `none`: een gewoon voorstel. De verenigde vergadering kan het alleen
"voor zover de betreffende artikelen van hoofdstuk 2 dit toelaten". -/
@[artikel "82" 1, artikel "82" 2]
def art82_magIndienen (onderwerp : Option VerenigdVoorstel) : Indiener → Bool
  | .koning => true
  | .tweedeKamer => onderwerp.isNone
  | .verenigdeVergadering => onderwerp.any fun o => !alleenKoning o
  | .eersteKamer => false

/-- De Eerste Kamer heeft geen recht van initiatief, bij geen enkel onderwerp. -/
theorem art82_eersteKamer (o : Option VerenigdVoorstel) : art82_magIndienen o .eersteKamer = false := rfl

/-- Wie een opvolger wil uitsluiten of benoemen, of de Koning het gezag wil laten neerleggen, is op de regering aangewezen. Bij de
zes andere onderwerpen kunnen de Staten-Generaal zelf beginnen. -/
theorem art82_lid2_initiatief (o : VerenigdVoorstel) :
    art82_magIndienen (some o) .verenigdeVergadering = false ↔
      o = .uitsluiting ∨ o = .benoemingOpvolger ∨ o = .neerleggenOfHervatten := by
  cases o <;> decide

/-- Art. 82 lid 3: een voorstel van de Kamer of de verenigde vergadering wordt "door een of meer leden" aanhangig gemaakt. -/
@[artikel "82" 3]
def art82_lid3_aanhangig (indieners : Nat) : Bool := decide (1 ≤ indieners)

/-! ## Art. 83–87: de weg van een voorstel -/

/-- De twee routes: eerst de Tweede en dan de Eerste Kamer, of de verenigde vergadering. -/
@[artikel "83"]
inductive Route where
  | tweeKamers | verenigdeVergadering
  deriving DecidableEq, Repr

/-- Art. 83: waar een voorstel van de Koning heen gaat. -/
@[artikel "83"]
def art83_route (onderwerp : Option VerenigdVoorstel) : Route := if onderwerp.isSome then .verenigdeVergadering else .tweeKamers

/-- Waar een voorstel staat. -/
@[artikel "84", artikel "85", artikel "86", artikel "87"]
inductive Fase where
  /-- Bij de Tweede Kamer of de verenigde vergadering. -/
  | aanhangig
  | bijEersteKamer
  /-- Aangenomen door de Staten-Generaal, nog niet bekrachtigd. -/
  | aangenomen
  | wet
  | verworpen
  | ingetrokken
  deriving DecidableEq, Repr

/-- Wat er met een voorstel kan gebeuren. -/
@[artikel "84", artikel "85", artikel "86", artikel "87"]
inductive Handeling where
  | gewijzigd
  | tweedeKamerNeemtAan
  | eersteKamerNeemtAan
  | verenigdeVergaderingNeemtAan
  | verworpen
  | ingetrokken
  | bekrachtigd
  deriving DecidableEq, Repr

/-- Art. 84–87: het gevolg van een handeling.

* Wijzigen kan tot de Tweede Kamer of de verenigde vergadering het voorstel heeft aangenomen (art. 84). De Eerste Kamer
  overweegt het voorstel "zoals het door de Tweede Kamer aan haar is gezonden" (art. 85).
* Intrekken kan "zolang een voorstel van wet niet door de Staten-Generaal is aangenomen" (art. 86).
* Een voorstel wordt wet "zodra het door de Staten-Generaal is aangenomen en door de Koning is bekrachtigd" (art. 87). -/
@[artikel "84" 1, artikel "84" 2, artikel "85", artikel "86" 1, artikel "86" 2, artikel "87" 1]
def stap (r : Route) : Fase → Handeling → Option Fase
  | .aanhangig, .gewijzigd => some .aanhangig
  | .aanhangig, .tweedeKamerNeemtAan => if r = .tweeKamers then some .bijEersteKamer else none
  | .aanhangig, .verenigdeVergaderingNeemtAan => if r = .verenigdeVergadering then some .aangenomen else none
  | .aanhangig, .verworpen => some .verworpen
  | .aanhangig, .ingetrokken => some .ingetrokken
  | .bijEersteKamer, .eersteKamerNeemtAan => some .aangenomen
  | .bijEersteKamer, .verworpen => some .verworpen
  | .bijEersteKamer, .ingetrokken => some .ingetrokken
  | .aangenomen, .bekrachtigd => some .wet
  | _, _ => none

/-- Een reeks handelingen vanaf een fase. -/
def doorloop (r : Route) : Fase → List Handeling → Option Fase
  | f, [] => some f
  | f, h :: hs => (stap r f h).bind (doorloop r · hs)

/-- Een verworpen of ingetrokken voorstel wordt geen wet meer. -/
theorem doorloop_afgelopen (r : Route) (hs : List Handeling) :
    doorloop r .verworpen hs ≠ some .wet ∧ doorloop r .ingetrokken hs ≠ some .wet := by
  cases hs with
  | nil => simp [doorloop]
  | cons x xs => cases r <;> cases x <;> simp [doorloop, stap]

private theorem doorloop_naarWet (hs : List Handeling) (f : Fase) (h : doorloop .tweeKamers f hs = some .wet) :
    (f = .aanhangig → [.tweedeKamerNeemtAan, .eersteKamerNeemtAan, .bekrachtigd] ⊆ hs) ∧
      (f = .bijEersteKamer → [.eersteKamerNeemtAan, .bekrachtigd] ⊆ hs) ∧ (f = .aangenomen → .bekrachtigd ∈ hs) := by
  induction hs generalizing f with
  | nil => simp only [doorloop, Option.some.injEq] at h; subst h; simp
  | cons x xs ih =>
    have hv := (doorloop_afgelopen .tweeKamers xs).1
    have hi := (doorloop_afgelopen .tweeKamers xs).2
    simp only [doorloop] at h
    cases hf : stap .tweeKamers f x with
    | none => simp [hf] at h
    | some g =>
      rw [hf] at h
      have := ih g h
      cases f <;> cases x <;> simp_all [stap] <;> subst hf <;> simp_all

/-- Art. 81 en 87: langs de gewone route wordt geen voorstel wet zonder de Tweede Kamer, de Eerste Kamer en de bekrachtiging. -/
@[artikel "81", artikel "87" 1]
theorem wet_vereist (hs : List Handeling) (h : doorloop .tweeKamers .aanhangig hs = some .wet) :
    .tweedeKamerNeemtAan ∈ hs ∧ .eersteKamerNeemtAan ∈ hs ∧ .bekrachtigd ∈ hs := by
  have := (doorloop_naarWet hs .aanhangig h).1 rfl
  simpa using this

/-- Art. 85: de Eerste Kamer heeft geen recht van amendement, en de regering kan daar ook niets meer wijzigen. -/
theorem art85_geenAmendement (r : Route) : stap r .bijEersteKamer .gewijzigd = none := rfl

/-- Art. 86: na aanvaarding door de Staten-Generaal kan niemand het voorstel nog intrekken. De Koning kan dan alleen nog wel of
niet bekrachtigen; een termijn daarvoor noemt de Grondwet niet. -/
theorem art86_naAanneming (r : Route) (h : Handeling) : (stap r .aangenomen h).isSome = true ↔ h = .bekrachtigd := by
  cases h <;> simp [stap]

/-- Een voorstel dat in de Tweede Kamer is gewijzigd en daarna overal is aangenomen. -/
example : doorloop .tweeKamers .aanhangig
    [.gewijzigd, .tweedeKamerNeemtAan, .eersteKamerNeemtAan, .bekrachtigd] = some .wet := by decide

/-- Wie een aanhangig voorstel kan wijzigen of intrekken. -/
@[artikel "84", artikel "86"]
inductive Betrokkene where
  | regering
  /-- De Tweede Kamer of verenigde vergadering, op voorstel van een of meer leden. -/
  | vergadering
  /-- Het lid of de leden die het voorstel aanhangig maakten. -/
  | aanhangigMakers
  deriving DecidableEq, Repr

/-- Art. 84: amendementen van de Kamer, en wijziging door de indiener. Bij een initiatiefvoorstel zijn dat de leden die het
aanhangig maakten, niet de regering. -/
@[artikel "84" 1, artikel "84" 2]
def art84_magWijzigen (initiatiefUitVergadering : Bool) : Betrokkene → Bool
  | .vergadering => true
  | .regering => !initiatiefUitVergadering
  | .aanhangigMakers => initiatiefUitVergadering

/-- Art. 86: intrekken kan alleen de indiener. Bij een initiatiefvoorstel zijn dat tot de aanneming door de Tweede Kamer de leden
(lid 2); daarna is de Tweede Kamer zelf de indiener (lid 1). -/
@[artikel "86" 1, artikel "86" 2]
def art86_magIntrekken (initiatiefUitVergadering aangenomenDoorTweedeKamer : Bool) : Betrokkene → Bool
  | .regering => !initiatiefUitVergadering
  | .aanhangigMakers => initiatiefUitVergadering && !aangenomenDoorTweedeKamer
  | .vergadering => initiatiefUitVergadering && aangenomenDoorTweedeKamer

/-- Er is in elke situatie precies één die kan intrekken. -/
theorem art86_precies_een (i a : Bool) :
    ([Betrokkene.regering, .vergadering, .aanhangigMakers].filter (art86_magIntrekken i a)).length = 1 := by
  cases i <;> cases a <;> decide

/-- Art. 87 lid 2: de Koning laat weten of hij bekrachtigt. Tot er een regeling is, gebeurt dat met de formulieren van additioneel
artikel XIX: "De Koning bewilligt in het voorstel." of "De Koning houdt het voorstel in overweging." -/
@[artikel "87" 2, artikel "XIX"]
def art87_lid2_formulier (bekrachtigt : Bool) : String :=
  if bekrachtigt then "De Koning bewilligt in het voorstel." else "De Koning houdt het voorstel in overweging."

/-! ## Art. 88 en 89: bekendmaking en lagere voorschriften -/

/-- Art. 88 en 89 lid 3: wetten en amvb's "treden niet in werking voordat zij zijn bekendgemaakt". Interpretatiekeuze: "voordat"
laat inwerkingtreding op de dag van bekendmaking toe. -/
@[artikel "88", artikel "89" 3]
def art88_89_inwerkingMogelijk (bekendgemaakt : Option Dag) (inwerking : Dag) : Bool :=
  bekendgemaakt.any fun b => decide (b ≤ inwerking)

/-- Art. 88 en 89 lid 3: de wet regelt bekendmaking en inwerkingtreding. -/
@[artikel "88", artikel "89" 3]
def art88_89_regeling : Opdracht := ⟨.regelen, true⟩

vereist Bekendmakingswet art "4" voor art88_89_regeling omdat "plaatsing in het Staatsblad"
vereist Bekendmakingswet art "8" voor art88_89_inwerkingMogelijk omdat "geen inwerkingtreding vóór bekendmaking"

/-- Een algemeen verbindend voorschrift van het Rijk dat geen wet is. -/
@[artikel "89"]
structure LagerVoorschrift where
  /-- Een amvb wordt bij koninklijk besluit vastgesteld (lid 1); andere voorschriften van het Rijk niet altijd. -/
  isAmvb : Bool
  bijKoninklijkBesluit : Bool
  /-- "door straffen te handhaven" -/
  doorStraffenGehandhaafd : Bool
  grondslag : Grondslag
  /-- Waar de op te leggen straffen zijn bepaald. -/
  straffenBepaaldBij : Grondslag := .geen
  deriving DecidableEq, Repr

/-- Art. 89 lid 1, 2 en 4. "Voorschriften, door straffen te handhaven, worden daarin alleen gegeven krachtens de wet. De wet
bepaalt de op te leggen straffen." Lid 4 breidt dat uit tot andere voorschriften van het Rijk, zoals een ministeriële regeling. -/
@[artikel "89" 1, artikel "89" 2, artikel "89" 4]
def art89_geldig (v : LagerVoorschrift) : Bool :=
  (!v.isAmvb || v.bijKoninklijkBesluit) &&
    (!v.doorStraffenGehandhaafd || (bijOfKrachtensDeWet v.grondslag && bijDeWet v.straffenBepaaldBij))

vereist WetEconomischeDelicten voor art89_geldig omdat "straffen op overtreding van voorschriften krachtens andere wetten"

/-- Zonder wettelijke grondslag mag een amvb wel voorschriften geven, zolang er geen straf op staat. -/
example : art89_geldig ⟨true, true, false, .geen, .geen⟩ = true := rfl

/-- De straf zelf kan de wetgever niet aan de regering overlaten. -/
theorem art89_strafBijDeWet (v : LagerVoorschrift) (h : v.doorStraffenGehandhaafd = true) (hg : art89_geldig v = true) :
    v.straffenBepaaldBij = .wet := by
  cases hs : v.straffenBepaaldBij <;> simp_all [art89_geldig, bijDeWet]

end Wetgeving.Grondwet
