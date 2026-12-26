import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenbesluit 2000, art. 6.6.0 en 6.6a: ongewenst verklaren naast een inreisverbod

Bron: BWBR0011825, toestand 17 december 2026 (Stb. 2026, 473, sinds 17 december 2026). <https://wetten.overheid.nl/BWBR0011825/2026-12-17>

Sinds die dag kan de minister iemand ongewenst verklaren die onder de Terugkeerrichtlijn valt (art. 67 lid 1 van de wet, "onverminderd artikel 66a"). Daarom gelden de uitzonderingen voor een inreisverbod nu
ook hier.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

/-- De omstandigheden van art. 6.5 lid 2 onder a–g. -/
@[artikel "6.5" 2]
inductive Beschermdeomstandigheid where
  /-- a: bedenktijd voor aangifte van mensenhandel of mensensmokkel. -/
  | bedenktijdMensenhandel
  /-- b: vergunning als slachtoffer of getuige die aangifte doet. -/
  | aangever
  /-- c: slachtoffer van huiselijk of eergerelateerd geweld. -/
  | geweld
  /-- d: achtergelaten in het land van herkomst. -/
  | achtergelaten
  /-- e: kan buiten zijn schuld niet vertrekken. -/
  | buitenSchuld
  /-- f. -/
  | minderjarig
  /-- g: Associatiebesluit 1/80 EEG/Turkije. -/
  | associatie
  deriving DecidableEq, Repr

/-- Art. 6.6.0 met art. 6.5 lid 2 en 4: ongewenstverklaring blijft achterwege. Van de uitzonderingen kan worden afgeweken bij gevaar voor de openbare orde, openbare veiligheid of nationale veiligheid. Zij
gelden alleen als de Terugkeerrichtlijn van toepassing is. -/
@[artikel "6.6.0" 1, artikel "6.6.0" 2, artikel "6.5" 4]
def art6_6_0_achterwege (terugkeerrichtlijn : Bool) (omstandigheden : List Beschermdeomstandigheid) (afgewekenWegensGevaar : Bool) : Bool :=
  terugkeerrichtlijn && !omstandigheden.isEmpty && !afgewekenWegensGevaar

/-- **Ook een minderjarige kan ongewenst worden verklaard als hij een gevaar is.** De bescherming is geen verbod. -/
theorem art6_6_0_minderjarige :
    art6_6_0_achterwege true [.minderjarig] false = true ∧ art6_6_0_achterwege true [.minderjarig] true = false := by decide

vereist Vreemdelingenwet2000 art "67" lid 1 voor art6_6_0_achterwege omdat "wanneer de minister iemand ongewenst kan verklaren"

/-- Art. 6.6a: is er ook een inreisverbod, dan vervalt de ongewenstverklaring als de duur daarvan is verstreken. De duur loopt vanaf het vertrek uit Nederland (art. 66a lid 4 van de wet). `none`: zij vervalt niet
vanzelf. -/
@[artikel "6.6a"]
def art6_6a_vervaltOp (vertrokken : Option Dag) (inreisverbodInJaren : Option Nat) : Option Dag :=
  match vertrokken, inreisverbodInJaren with
  | some v, some n => some (Kalender.jarenLater v n)
  | _, _ => none

/-- **Wie niet vertrekt, blijft ongewenst**: zonder vertrek begint de duur van het inreisverbod niet te lopen. Zonder inreisverbod vervalt de verklaring ook na vertrek niet vanzelf. -/
theorem art6_6a_zonderVertrek (n v : Nat) : art6_6a_vervaltOp none (some n) = none ∧ art6_6a_vervaltOp (some v) none = none := ⟨rfl, rfl⟩

end Wetgeving.Vreemdelingenbesluit2000
