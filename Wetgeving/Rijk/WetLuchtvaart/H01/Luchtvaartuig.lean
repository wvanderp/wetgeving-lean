import Basis.Verwijzing
/-!
# Wet luchtvaart, art. 1.1 lid 1: luchtvaartuig

Bron: BWBR0005555, toestand 1 januari 2024 (`BWBR0005555_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005555/2024-02-09>

"luchtvaartuig: toestel, dat in de dampkring kan worden gehouden ten gevolge van krachten, die de
lucht daarop uitoefent, anders dan de krachten van de lucht tegen het aardoppervlak".

APV 4:9b lid 3 zondert "vaartuigen als bedoeld in de Wet luchtvaart" uit. De wet kent alleen
*luchtvaartuigen*; we lezen dat begrip. De definitie noemt drie elementen. De natuurkundige zijn
feiten; of iets een "toestel" is, is een kwestie van uitleg.
-/

namespace Wetgeving.WetLuchtvaart

/-- De kracht die een voorwerp in de dampkring houdt. -/
inductive Draagkracht where
  /-- Aerostatisch: opwaartse kracht van de verdrongen lucht (ballon, luchtschip). -/
  | opwaarts
  /-- Aerodynamisch: vleugels, rotoren of vlieger. -/
  | aerodynamisch
  /-- Een luchtkussen tegen het aardoppervlak (hovercraft). -/
  | luchtkussen
  /-- Geen kracht van de lucht: raket of geworpen voorwerp. -/
  | geen
  deriving DecidableEq, Repr

/-- De krachten "die de lucht daarop uitoefent, anders dan de krachten van de lucht tegen het
aardoppervlak". -/
def Draagkracht.vanDeLucht : Draagkracht → Bool
  | .opwaarts | .aerodynamisch => true
  | .luchtkussen | .geen => false

structure Voorwerp where
  /-- Uitleg: het voorwerp is een "toestel". -/
  toestel : Bool
  draagkracht : Draagkracht
  deriving DecidableEq, Repr

/-- **Art. 1.1 lid 1**, "luchtvaartuig". Koppelpunt voor APV 4:9b lid 3. -/
@[artikel "1.1"]
def art1_1_luchtvaartuig (v : Voorwerp) : Bool := v.toestel && v.draagkracht.vanDeLucht

/-- Een bemande luchtballon (een toestel met opwaartse kracht) is een luchtvaartuig. -/
theorem art1_1_bemandeBallon : art1_1_luchtvaartuig ⟨true, .opwaarts⟩ = true := rfl

/-- Een hovercraft is geen luchtvaartuig. -/
theorem art1_1_hovercraft (t : Bool) : art1_1_luchtvaartuig ⟨t, .luchtkussen⟩ = false := by
  cases t <;> rfl

/-- Of een feest- of wensballon een luchtvaartuig is, hangt alleen af van het woord "toestel":
aan de andere elementen voldoet elke ballon die opstijgt. -/
theorem art1_1_ballon_alleenToestel (t : Bool) : art1_1_luchtvaartuig ⟨t, .opwaarts⟩ = t := by
  cases t <;> rfl

end Wetgeving.WetLuchtvaart
