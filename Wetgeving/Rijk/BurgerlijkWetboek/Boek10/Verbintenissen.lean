import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 13 en 14: verbintenissen (art. 10:153 t/m 10:159)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Rome I (`Europa/VerordeningRomeI`) heeft nog geen regels; Rome II heeft geen map. Welk recht zij aanwijzen, is invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:153: de verordening die de titel «Rome I» noemt. -/
@[artikel "10:153"]
def art10_153_romeI : String := "Verordening (EG) nr. 593/2008"

/-- Art. 10:154: voor een verbintenis buiten Rome I en de geldende verdragen, die als verbintenis uit overeenkomst kan worden aangemerkt, geldt Rome I
overeenkomstig. `toepasselijk`: de regelingen die rechtstreeks op haar van toepassing zijn. -/
@[artikel "10:154"]
def art10_154_overeenkomstig (toepasselijk : List String) (verdragDekt alsOvereenkomst : Bool) : Bool :=
  !toepasselijk.contains art10_153_romeI && !verdragDekt && alsOvereenkomst

/-- **Alleen voor het restgebied.** -/
theorem art10_154_restgebied : art10_154_overeenkomstig [] false true = true ∧ art10_154_overeenkomstig [art10_153_romeI] false true = false ∧
    art10_154_overeenkomstig [] true true = false ∧ art10_154_overeenkomstig [] false false = false := by decide

/-- Art. 10:155: bij de gevallen van art. 7 lid 3, tweede alinea, Rome I (verzekeringen) kunnen partijen kiezen volgens art. 3 Rome I.
`geval`: het is zo'n geval; `keuzeVolgensArt3`: de keuze voldoet aan dat artikel. -/
@[artikel "10:155"]
def art10_155_keuze (geval keuzeVolgensArt3 : Bool) : Bool := geval && keuzeVolgensArt3

vereist VerordeningRomeI art "3" voor art10_155_keuze omdat "de rechtskeuze die art. 10:155 toelaat, is die van art. 3 Rome I"

theorem art10_155 : art10_155_keuze true true = true ∧ art10_155_keuze true false = false ∧ art10_155_keuze false true = false := by decide

/-- Art. 10:156: voor art. 7 lid 4 onder b Rome I: een verzekering voor risico's met een verzekeringsplicht volgt het recht van de lidstaat die de
plicht oplegt. `none`: geen plicht, het artikel zegt niets. -/
@[artikel "10:156"]
def art10_156_recht (verplichtDoor : Option Staat) : Option Staat := verplichtDoor

vereist VerordeningRomeI art "7" lid 4 voor art10_156_recht omdat "art. 10:156 vult art. 7 lid 4 onder b Rome I in"

theorem art10_156 : art10_156_recht (some "D") = some "D" ∧ art10_156_recht none = none := ⟨rfl, rfl⟩

/-- Art. 10:157: de verordening die de titel «Rome II» noemt. -/
@[artikel "10:157"]
def art10_157_romeII : String := "Verordening (EG) nr. 864/2007"

/-- De verdragen die Rome II volgens art. 10:158 onverlet laat. -/
inductive Nietcontractueel where
  /-- Haags Verkeersongevallenverdrag 1971 (Trb. 1971, 118). -/
  | verkeersongeval
  /-- Haags Productaansprakelijkheidsverdrag 1973 (Trb. 1974, 84). -/
  | productaansprakelijkheid
  | anders
  deriving DecidableEq, Repr

/-- Art. 10:158 lid 1: welk recht geldt: op het terrein van een van de twee verdragen wat dat verdrag aanwijst, anders Rome II. -/
@[artikel "10:158" 1]
def art10_158_recht (terrein : Nietcontractueel) (verdrag romeII : Staat) : Staat :=
  if terrein = .anders then romeII else verdrag

/-- **Bij verkeersongevallen en producten gaan de Haagse verdragen voor Rome II.** -/
theorem art10_158_voorrang : art10_158_recht .verkeersongeval "V" "R" = "V" ∧ art10_158_recht .productaansprakelijkheid "V" "R" = "V" ∧
    art10_158_recht .anders "V" "R" = "R" := by decide

/-- Art. 10:159: voor een verbintenis buiten Rome II en de geldende verdragen die als onrechtmatige daad kan worden aangemerkt, geldt Rome II
overeenkomstig (`volgensRomeII`), maar op verbintenissen uit de uitoefening van Nederlands openbaar gezag Nederlands recht. `none`: buiten dit
artikel. -/
@[artikel "10:159"]
def art10_159_recht (toepasselijk : List String) (verdragDekt alsOnrechtmatigeDaad nederlandsOpenbaarGezag : Bool) (volgensRomeII : Staat) :
    Option Staat :=
  if !toepasselijk.contains art10_157_romeII && !verdragDekt && alsOnrechtmatigeDaad then
    some (if nederlandsOpenbaarGezag then nederland else volgensRomeII)
  else none

/-- **Nederlands openbaar gezag valt nooit onder vreemd recht.** -/
theorem art10_159_gezag : art10_159_recht [] false true true "F" = some nederland ∧ art10_159_recht [] false true false "F" = some "F" ∧
    art10_159_recht [art10_157_romeII] false true true "F" = none ∧ art10_159_recht [] true true false "F" = none ∧
    art10_159_recht [] false false false "F" = none := by decide

end Wetgeving.BurgerlijkWetboek
