import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Asielvergunning

/-!
# Vreemdelingenbesluit 2000, art. 3.105 en 3.106: gezinsleden van wie asiel kreeg

Bron: BWBR0011825, toestand 17 december 2026 (Stb. 2026, 128). <https://wetten.overheid.nl/BWBR0011825/2026-12-17>
-/

namespace Wetgeving.Vreemdelingenbesluit2000

open Vreemdelingenwet2000 (Nareis)

/-- De middelen van de hoofdpersoon. Bedragen in eurocent per maand. -/
@[artikel "3.105"]
structure Middelen where
  /-- Art. 3.73: uit toegestane arbeid, een premie-uitkering of eigen vermogen, met afdracht van premie en belasting. -/
  zelfstandig : Bool
  inkomen : Nat
  /-- Art. 3.74 lid 1 onder a: het minimumloon met vakantiebijslag. -/
  minimumloon : Nat
  /-- Art. 3.75: nog een jaar beschikbaar, of een van de andere gevallen van dat artikel. -/
  duurzaam : Bool
  deriving DecidableEq, Repr

/-- Art. 3.105: voor art. 29d lid 2 onder b van de wet gelden art. 3.73, 3.74 lid 1 onder a en 3.75. De woorden "in ieder geval" van art. 3.74 gelden niet. Het minimumloon is dus een harde grens: wie
minder heeft, heeft niet genoeg, ook niet in een bijzonder geval. -/
@[artikel "3.105"]
def Middelen.voldoende (m : Middelen) : Bool := m.zelfstandig && decide (m.minimumloon ≤ m.inkomen) && m.duurzaam

/-- **Eén cent onder het minimumloon, en het gezin van een subsidiair beschermde kan worden geweigerd**, ook na de wachttijd van twee jaar. -/
theorem art3_105_minimumloon (n : Nareis) (m : Middelen) (op : Dag) (hv : n.hoofdIsAlleenstaandeMinderjarige = false) (h : m.inkomen < m.minimumloon) :
    Vreemdelingenwet2000.art29d_kanWeigeren { n with voldoendeMiddelen := m.voldoende } op = true := by
  simp [Vreemdelingenwet2000.art29d_kanWeigeren, Middelen.voldoende, hv, Nat.not_le.2 h]

/-- Een verbroken huwelijks- of gezinsleven met de hoofdpersoon (art. 32 lid 5 onder d van de wet). -/
@[artikel "3.106" 1, artikel "3.106" 2]
structure Verbreking where
  /-- Lid 1: door het overlijden van de hoofdpersoon. -/
  overlijden : Bool := false
  /-- Lid 1: het gezinslid is of dreigt slachtoffer te worden van eergerelateerd of huiselijk geweld. -/
  geweld : Bool := false
  /-- Lid 2: het gezinslid was minderjarig toen het de vergunning kreeg. -/
  minderjarigBijVerlening : Bool := false
  vergunningSinds : Dag
  deriving DecidableEq, Repr

/-- Art. 3.106: de vergunning wordt om die reden niet ingetrokken. Lid 2 eist dat het gezinslid haar "langer dan een jaar" had. -/
@[artikel "3.106" 1, artikel "3.106" 2]
def Verbreking.behoudtVergunning (v : Verbreking) (op : Dag) : Bool :=
  v.overlijden || v.geweld || (v.minderjarigBijVerlening && decide (Kalender.jarenLater v.vergunningSinds 1 < op))

/-- Wie als kind kwam, is na een jaar niet meer afhankelijk van het gezin. Een volwassen echtgenoot die zonder geweld scheidt, blijft dat wel. -/
theorem art3_106_verschil (d op : Dag) (h : Kalender.jarenLater d 1 < op) :
    ({ minderjarigBijVerlening := true, vergunningSinds := d } : Verbreking).behoudtVergunning op = true ∧
    ({ vergunningSinds := d } : Verbreking).behoudtVergunning op = false := by
  simp [Verbreking.behoudtVergunning, h]

end Wetgeving.Vreemdelingenbesluit2000
