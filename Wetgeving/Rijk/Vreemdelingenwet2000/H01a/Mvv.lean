import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenwet 2000, hoofdstuk 1a: de machtiging tot voorlopig verblijf (mvv)

Bron: BWBR0011823, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Er zijn twee stappen: de minister *verleent* de mvv (art. 2k, 2p) en de vertegenwoordiging *geeft haar af*
aan de vreemdeling in persoon (art. 2s lid 3). Pas na de afgifte heeft de vreemdeling een visum.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Art. 1a onder b: een mvv is een visum voor verblijf van meer dan 90 dagen. -/
@[artikel "1a"]
def art1a_b_mvvNodigeDuur (verblijfsduurInDagen : Nat) : Bool := decide (90 < verblijfsduurInDagen)

/-- Art. 2p: de gronden waarop de minister een mvv kan verlenen. -/
@[artikel "2p"]
structure Verleningsgrond where
  /-- Lid 1: voldoet aantoonbaar aan de vereisten voor toegang en een verblijfsvergunning. -/
  voldoetAanVereisten : Bool := false
  /-- Lid 2: een wezenlijk Nederlands belang. -/
  wezenlijkNederlandsBelang : Bool := false
  /-- Lid 2: klemmende redenen van humanitaire aard. -/
  klemmendeHumanitaireRedenen : Bool := false
  /-- Lid 2: het belang van de internationale betrekkingen vordert de verlening. -/
  internationaleBetrekkingen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2k onder a en 2p: de minister kan de mvv verlenen. -/
@[artikel "2k", artikel "2p"]
def art2p_kanVerlenen (g : Verleningsgrond) : Bool :=
  g.voldoetAanVereisten || g.wezenlijkNederlandsBelang || g.klemmendeHumanitaireRedenen ||
    g.internationaleBetrekkingen

/-- Art. 2r lid 1: tot en met wanneer de verleende mvv kan worden afgegeven: drie maanden na de dagtekening
van de kennisgeving. Is er in het land van herkomst of bestendig verblijf geen vertegenwoordiging, dan kan
de minister eenmaal met hooguit drie maanden verlengen. -/
@[artikel "2r" 1]
def art2r_lid1_uitersteAfgifte (dagtekening : Datum) (geenVertegenwoordiging : Bool)
    (verlengingInMaanden : Nat) : Datum :=
  dagtekening.plusMaanden (3 + if geenVertegenwoordiging then min 3 verlengingInMaanden else 0)

/-- De plichten rond aanvraag en afgifte van art. 2s. -/
@[artikel "2s"]
inductive Mvvplicht where
  /-- Lid 1: waar en door wie de aanvraag wordt ingediend. -/
  | plaatsAanvraag
  /-- Lid 2: de aanvraag in persoon, in bij AMvB bepaalde gevallen. -/
  | aanvraagInPersoon
  /-- Lid 3: de afgifte aan de vreemdeling in persoon bij de vertegenwoordiging. -/
  | afgifteInPersoon
  deriving DecidableEq, Repr

/-- Art. 2s lid 4: de minister kan, in overeenstemming met de minister van Buitenlandse Zaken, vrijstelling
of ontheffing verlenen "van de verplichtingen, bedoeld in het eerste en tweede lid". Lid 3 staat er niet bij. -/
@[artikel "2s" 4]
def art2s_lid4_ontheffingMogelijk : Mvvplicht → Bool
  | .plaatsAanvraag | .aanvraagInPersoon => true
  | .afgifteInPersoon => false

/-- De afgifte van een verleende mvv. -/
@[artikel "2s" 3]
structure Afgifte where
  verleend : Bool
  /-- De afgiftetermijn van art. 2r lid 1 loopt nog. -/
  binnenTermijn : Bool
  /-- De vreemdeling verschijnt zelf bij de vertegenwoordiging. -/
  inPersoonBijVertegenwoordiging : Bool
  /-- Een ontheffing die de minister voor deze plicht wil geven. -/
  ontheffing : Option Mvvplicht := none
  deriving DecidableEq, Repr

/-- Art. 2r lid 1 en 2s lid 3 en 4: de mvv kan worden afgegeven. -/
@[artikel "2s" 3]
def art2s_lid3_kanAfgeven (a : Afgifte) : Bool :=
  a.verleend && a.binnenTermijn &&
    (a.inPersoonBijVertegenwoordiging ||
      (a.ontheffing == some .afgifteInPersoon && art2s_lid4_ontheffingMogelijk .afgifteInPersoon))

/-- Wie de vertegenwoordiging niet kan bereiken, krijgt de verleende mvv niet: ook een ontheffing helpt
niet. -/
theorem art2s_lid3_nietZonderVerschijnen (a : Afgifte) (h : a.inPersoonBijVertegenwoordiging = false) :
    art2s_lid3_kanAfgeven a = false := by
  simp [art2s_lid3_kanAfgeven, art2s_lid4_ontheffingMogelijk, h]

/-- Voor een verblijf van precies 90 dagen is geen mvv nodig; vanaf de eenennegentigste wel. -/
theorem art1a_b_grens : art1a_b_mvvNodigeDuur 90 = false ∧ art1a_b_mvvNodigeDuur 91 = true := by decide

/-- Wie niet aan de vereisten voldoet, kan toch een mvv krijgen, maar alleen op een van de drie gronden van lid 2. -/
theorem art2p_afwijking (g : Verleningsgrond) (h : g.voldoetAanVereisten = false) :
    art2p_kanVerlenen g = true ↔
      g.wezenlijkNederlandsBelang = true ∨ g.klemmendeHumanitaireRedenen = true ∨ g.internationaleBetrekkingen = true := by
  simp [art2p_kanVerlenen, h, or_assoc]

/-- Is er een vertegenwoordiging, dan is er geen verlenging. Is zij er niet, dan houdt het na zes maanden op, hoeveel de minister ook zou willen geven. -/
theorem art2r_lid1_grens (d : Datum) (n : Nat) (h : 3 ≤ n) :
    art2r_lid1_uitersteAfgifte d false n = d.plusMaanden 3 ∧ art2r_lid1_uitersteAfgifte d true n = d.plusMaanden 6 := by
  simp [art2r_lid1_uitersteAfgifte, Nat.min_eq_left h]

example : art2r_lid1_uitersteAfgifte ⟨2026, 3, 31⟩ true 3 = ⟨2026, 9, 30⟩ := by decide

end Wetgeving.Vreemdelingenwet2000
