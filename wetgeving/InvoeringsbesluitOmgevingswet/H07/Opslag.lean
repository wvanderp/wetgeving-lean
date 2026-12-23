import wetgeving.InvoeringsbesluitOmgevingswet.H07.Geluid

/-!
# Bruidsschat, art. 22.53, 22.240 en 22.246, en de optelsom per soort overlast

Stb. 2020, 400. Zwerfvuil (APV 2:14 lid 3), vaste mest en kuilvoer (APV 4:13 lid 1 onder d en lid 3),
en het koppelpunt `bruidsschat_voorziet` voor APV 4:6, 4:6a, 4:6b en 5:32.
-/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

/-- Art. 22.53: materialen die van de activiteit afkomstig zijn, worden binnen 25 m van de
begrenzing van de locatie verwijderd. -/
def art22_53_regelt (a : Activiteitfeiten) (afstandM : Nat) : Bool :=
  art22_41_vanToepassing a && decide (afstandM ≤ 25)

/-- Een opslag van mest of voer. Volume in hele m³. -/
inductive Agrarischeopslag where
  /-- Vaste mest; `minstensTweeWeken`: niet korter dan twee weken op één plek. -/
  | vasteMest (volume : Nat) (minstensTweeWeken : Bool)
  /-- Kuilvoer of vaste bijvoedermiddelen. -/
  | kuilvoerOfBijvoer (volume : Nat)
  deriving DecidableEq, Repr

/-- Art. 22.240 en 22.246: § 22.3.23 of 22.3.24 is van toepassing. `omvatDoorBal`: de opslag hoort bij
een milieubelastende activiteit die het Bal in de daar genoemde artikelen aanwijst. -/
def art22_240_art22_246_regelt (a : Activiteitfeiten) (o : Agrarischeopslag) (omvatDoorBal : Bool) :
    Bool :=
  art22_41_vanToepassing a && !omvatDoorBal && match o with
    | .vasteMest v lang => decide (3 ≤ v) && decide (v ≤ 600) && lang
    | .kuilvoerOfBijvoer v => decide (3 < v)

/-- De grens ligt verschillend: precies 3 m³ mest is geregeld, precies 3 m³ kuilvoer niet. -/
theorem art22_240_art22_246_grens :
    let a : Activiteitfeiten := { plaats := .openErfOfTerrein, milieubelastend := true }
    art22_240_art22_246_regelt a (.vasteMest 3 true) false = true ∧
    art22_240_art22_246_regelt a (.kuilvoerOfBijvoer 3) false = false := by decide

/-- Voorziet de bruidsschat in deze overlast? De zorgplichten van art. 22.18 en 22.20 zijn volgens
de toelichting een "kapstokartikel" voor wat niet elders is geregeld. Of zo'n vangnet een "situatie
waarin wordt voorzien" oplevert, is niet uitgemaakt; daarom is het een parameter.
`kapstokTelt = true` volgt de tekst: die artikelen noemen overlast door geluid en dieren met name. -/
def bruidsschat_voorziet (kapstokTelt : Bool) (a : Activiteitfeiten) (o : Overlast) : Bool :=
  art22_44_regelt a o || (o == .geluid && par22_3_4_regelt a) ||
    kapstokTelt && (art22_18_regelt a o || art22_20_regelt a o)

/-- In de openbare buitenruimte voorziet de bruidsschat nooit, hoe men de kapstok ook leest. Daar
houden de hinderbepalingen van de APV hun volle betekenis. -/
theorem bruidsschat_openbare_ruimte (k : Bool) (a : Activiteitfeiten) (o : Overlast)
    (h : a.plaats = .openbareBuitenruimte) : bruidsschat_voorziet k a o = false := by
  simp [bruidsschat_voorziet, art22_44_regelt, par22_3_4_regelt,
    art22_41_openbare_ruimte_niet a h, art22_18_regelt, art22_20_regelt, h]

/-- Bij wonen hangt alles van de kapstok af: zonder die artikelen regelt de bruidsschat burenhinder
niet. -/
theorem bruidsschat_wonen_alleen_kapstok (a : Activiteitfeiten) (o : Overlast)
    (h : a.aard = .wonen) : bruidsschat_voorziet false a o = false := by
  simp [bruidsschat_voorziet, art22_44_regelt, par22_3_4_regelt, art22_41_vanToepassing,
    art22_41_lid2_uitgezonderd, h]

end Wetgeving.InvoeringsbesluitOmgevingswet
