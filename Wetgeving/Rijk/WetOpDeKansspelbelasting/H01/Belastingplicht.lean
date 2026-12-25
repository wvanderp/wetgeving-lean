import Basis.Verwijzing

/-!
# Wet op de kansspelbelasting, art. 1 en 2: wie betaalt, en over welk spel

Bron: BWBR0002359, toestand 1 januari 2026 (`BWBR0002359_2026-01-01_0.xml`).
<https://wetten.overheid.nl/BWBR0002359/2026-01-01>

Bij de meeste spelen betaalt de aanbieder. Alleen onder g, h en i betaalt de winnaar.
-/

namespace Wetgeving.WetOpDeKansspelbelasting

/-- De soorten spel die art. 1 apart noemt. -/
inductive Spelsoort where
  | casinospel | kansspelautomatenspel | sportweddenschap | totalisator
  /-- Al het andere, zoals een loterij, bingo of prijsvraag. -/
  | overig
  deriving DecidableEq, Repr

/-- De vergunning van de Wet op de kansspelen waaronder het spel wordt aangeboden. -/
inductive Vergunning where
  /-- Art. 27g lid 1. -/
  | speelcasino
  /-- Art. 30h lid 1. -/
  | speelautomaten
  /-- Art. 31a lid 1. -/
  | opAfstand
  /-- Art. 15 lid 1. -/
  | sportweddenschappen
  /-- Art. 23 lid 1. -/
  | totalisator
  /-- Een andere vergunning, zoals die voor de staatsloterij (art. 9). -/
  | andere
  deriving DecidableEq, Repr

/-- De feiten over een kansspel. -/
structure Kansspel where
  soort : Spelsoort
  vergunning : Option Vergunning
  /-- Met elektronische communicatiemiddelen en zonder fysiek contact. -/
  elektronisch : Bool := false
  promotioneel : Bool := false
  /-- Aangeboden of, bij automaten, geplaatst in Nederland. -/
  aangebodenInNederland : Bool := true
  /-- Art. 2 lid 6: een of meer organisatoren wonen of zijn gevestigd in Nederland. -/
  organisatorInNederland : Bool := true
  /-- Een of meer organisatoren wonen of zijn gevestigd in de Europese Unie of de Europese Economische Ruimte. -/
  organisatorInEer : Bool := true
  /-- Onder d: "tijdelijk zonder een vergunning" aangeboden. -/
  tijdelijkZonderVergunning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: een kansspel op afstand. Een spel met een andere vergunning dan die van art. 31a valt er niet onder, ook niet als het via
internet wordt gespeeld. -/
@[artikel "2" 2]
def art2_lid2_opAfstand (k : Kansspel) : Bool :=
  k.elektronisch && !k.promotioneel && (k.vergunning == none || k.vergunning == some .opAfstand)

/-- Art. 2 leden 6 en 7: binnenlands als een organisator in Nederland woont of is gevestigd, en anders buitenlands. -/
@[artikel "2" 6, artikel "2" 7]
def art2_lid6_binnenlands (k : Kansspel) : Bool := k.organisatorInNederland

/-- De onderdelen van art. 1. -/
@[artikel "1"]
inductive Onderdeel where
  | a | b | c | d | e | f | g | h | i
  deriving DecidableEq, Repr

/-- Art. 1 onder a tot en met f: de aanbieder is belastingplichtig. -/
@[artikel "1"]
def art1_aanbieder (k : Kansspel) : Onderdeel → Bool
  | .a => k.soort == .casinospel &&
      (k.vergunning == some .speelcasino || (k.aangebodenInNederland && !art2_lid2_opAfstand k))
  | .b => k.soort == .kansspelautomatenspel && !k.elektronisch && k.aangebodenInNederland && k.vergunning == some .speelautomaten
  | .c => k.soort == .kansspelautomatenspel && !k.elektronisch && k.aangebodenInNederland && k.vergunning != some .speelautomaten
  | .d => art2_lid2_opAfstand k && (k.vergunning == some .opAfstand || k.tijdelijkZonderVergunning)
  | .e => k.soort == .sportweddenschap && (k.vergunning == some .sportweddenschappen || k.aangebodenInNederland)
  | .f => k.soort == .totalisator && (k.vergunning == some .totalisator || k.aangebodenInNederland)
  | _ => false

/-- Valt het spel onder een van de onderdelen a tot en met f? -/
def aanbiederBetaalt (k : Kansspel) : Bool := [Onderdeel.a, .b, .c, .d, .e, .f].any (art1_aanbieder k)

/-- Art. 1 onder g, h en i: de winnaar is belastingplichtig. Onder h valt een casinospel, automatenspel, sportweddenschap of totalisator
uit de EER buiten de belasting. -/
@[artikel "1"]
def art1_winnaar (k : Kansspel) (winnaarInNederland : Bool) : Onderdeel → Bool
  | .g => art2_lid6_binnenlands k && !aanbiederBetaalt k
  | .h => !art2_lid6_binnenlands k && winnaarInNederland && !(k.soort != .overig && k.organisatorInEer) && !art2_lid2_opAfstand k
  | .i => art2_lid2_opAfstand k && winnaarInNederland && !art1_aanbieder k .d
  | _ => false

/-- Een gewone loterij in Nederland, met of zonder vergunning: de staatsloterij, maar ook een illegale loterij in een café. -/
def loterij (vergunning : Option Vergunning) (elektronisch : Bool := false) : Kansspel :=
  { soort := .overig, vergunning, elektronisch }

/-- **Een loterijprijs is belast bij de winnaar, met of zonder vergunning.** Waar de winnaar woont, maakt niet uit. -/
theorem art1_loterij_ongeachtVergunning (v : Option Vergunning) (w : Bool) :
    art1_winnaar (loterij v) w .g = true ∧ aanbiederBetaalt (loterij v) = false := by
  cases w <;> rcases v with _ | v <;> first | decide | (cases v <;> decide)

/-- **Een staatslot dat via internet is gekocht, is geen kansspel op afstand.** Het blijft onder g vallen. -/
theorem art1_staatslotOnline (w : Bool) :
    art2_lid2_opAfstand (loterij (some .andere) true) = false ∧ art1_winnaar (loterij (some .andere) true) w .g = true ∧
      art1_winnaar (loterij (some .andere) true) w .i = false := by
  cases w <;> decide

/-- **Een online loterij zonder vergunning, gegeven vanuit Nederland, valt letterlijk onder g én i.** Zie BEVINDINGEN.md. -/
theorem art1_illegaleOnlineLoterij_dubbel :
    art1_winnaar (loterij none true) true .g = true ∧ art1_winnaar (loterij none true) true .i = true := by decide

/-- Een prijs uit een buitenlandse loterij is belast als de winnaar in Nederland woont, ook binnen de Europese Unie. Voor een casino in de
EER geldt dat niet. -/
theorem art1_h_buitenland (w : Bool) :
    art1_winnaar { loterij none with aangebodenInNederland := false, organisatorInNederland := false } w .h = w ∧
      art1_winnaar { soort := .casinospel, vergunning := none, aangebodenInNederland := false, organisatorInNederland := false } w .h =
        false := by
  cases w <;> decide

end Wetgeving.WetOpDeKansspelbelasting
